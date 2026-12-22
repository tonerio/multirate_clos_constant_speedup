#!/usr/bin/env python3
# Copyright 2026 tonerio. Licensed under the Apache License, Version 2.0.
"""Independent finite checks. The universal statements are proved in Lean, not here."""

from fractions import Fraction as Q
from itertools import permutations, product
from json import loads
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def inventory():
    config = loads((ROOT / 'comparator.json').read_text())
    names = sorted(config['theorem_names'])
    check(len(set(names)) == len(names), 'repeated comparator target')
    for key in ('challenge_module', 'solution_module'):
        text = (ROOT / (config[key] + '.lean')).read_text()
        declared = sorted('MultirateClos.' + name for name in re.findall(r'^theorem (\w+)', text, re.M))
        check(names == declared, key + ' and comparator disagree')
    audit = (ROOT / 'scripts/Audit.lean').read_text()
    check(names == sorted(re.findall(r'^#print axioms (\S+)', audit, re.M)), 'axiom print list')
    modules = ['MultirateClos.' + p.stem for p in (ROOT / 'MultirateClos').glob('*.lean')]
    expected = sorted(modules + [config['solution_module']])
    check(expected == sorted(re.findall(r'^import all (\S+)', audit, re.M)), 'audit imports')
    print(f'Inventory: {len(names)} targets; {len(expected)} modules imported in full by the audit.')


def prices():
    # Successive nominal prices, starting with the third harmonic threshold.
    q = Q(24, 35)
    levels = [Q(1, 3), Q(1, 6), Q(1, 10), Q(48, 755), Q(1, 24), Q(1, 36)]
    # The first rank can afford a tighter population limit than the other ranks.
    limits = [(4, 5), (9, 9), (15, 15), (23, 23), (35, 35)]
    budget = q * levels[-1] / (1 - q)
    verified = 0
    lean = (ROOT / 'MultirateClos/Prices.lean').read_text()
    for a, b, (d, e) in zip(levels, levels[1:], limits):
        x = q * (a - (a - b) / d)
        y = q * (a - 2 * (a - b) / e)
        check(b <= y <= x <= q * a, 'nonmonotone rank thresholds')
        check((d + 1) * x >= 1 and (e + 1) * b >= 1, 'population limits')
        for value in (a, b, x, y):
            check(f'{value.numerator} / {value.denominator}' in lean, 'price table differs from Lean')
        for j, threshold in enumerate((q * a, x, y, b)):
            c = 0
            while c * threshold < 1:
                check(c * (q * a - threshold) <= j * q * (a - b), (a, b, threshold, j, c))
                verified += 1
                c += 1
        budget += q * a + x + y - 2 * b
    check(budget == Q(1035653881, 1684752300) < Q(123, 200), 'price budget')
    check(1 / q + Q(7, 6) + budget == Q(10916257337, 3369504600), 'unrounded speedup')
    check(1 / q + Q(7, 6) + Q(123, 200) == Q(81, 25), 'speedup')
    print(f'Prices: {verified} feasible rank/population pairs; budget {budget} <= 123/200.')


def order_count(m, d, ceiling):
    # Relabel the first order as the identity, then exhaust the second order.
    def acceptable(word):
        for i in range(d):
            hits = [0] * m
            for j in range(i, d):
                color = word[j]
                hits[color] += 1
                if m * hits[color] > j - i + 1 + m - int(ceiling):
                    return False
        return True
    words = {w for w in product(range(m), repeat=d) if acceptable(w)}
    good = total = 0
    for order in permutations(range(d)):
        total += 1
        if any(tuple(w[i] for i in order) in words for w in words):
            good += 1
    return good, total


def orders():
    binary = [order_count(2, d, False) for d in range(1, 7)]
    check(all(good == total for good, total in binary), 'binary weak bound')
    ceiling = order_count(2, 3, True)
    ternary = order_count(3, 4, False)
    check(ceiling == (2, 6) and ternary[0] < ternary[1], 'order obstructions')
    print(f'Orders: binary weak bound through 6 elements; binary ceiling {ceiling[0]}/{ceiling[1]}; '
          f'ternary weak bound {ternary[0]}/{ternary[1]}.')


def first_split(n, src, dst, rates, expected):
    """Enumerate all outer assignments using scaled integer loads."""
    check(len(src) == len(dst) == len(rates), 'array length mismatch')
    for endpoints in (src, dst):
        for port in set(endpoints):
            check(sum(r for p, r in zip(endpoints, rates) if p == port) <= 1, 'external load')
    denom = 1
    for r in rates:
        denom *= Q(r).denominator
    values = [int(denom * r) for r in rates]
    left = [(p // n) * n for p in src]
    offset = max(left) + n
    right = [offset + (p // n) * n for p in dst]
    best = sum(values)
    count = 0
    for colors in product(range(n), repeat=len(src)):
        load = [0] * (max(right) + n)
        for a, b, w, j in zip(left, right, values, colors):
            load[a + j] += w
            load[b + j] += w
        best = min(best, max(load))
        count += 1
    check(count == n ** len(src) and Q(best, denom) == expected, (n, best, denom, expected))
    return count


def witnesses():
    half = Q(1, 2)
    count = first_split(2, [0, 0, 1, 2, 3], [0, 2, 4, 1, 3], [half, half, 1, 1, 1], Q(3, 2))
    for n in (2, 3, 4):
        src = list(range(2 * n)) + [2 * n - 1]
        dst = list(range(1, n + 1)) + list(range(n + 2, 2 * n + 1)) + [n + 1, 0]
        count += first_split(n, src, dst, [1] * (2 * n - 1) + [half, half], Q(3, 2))
    for t in (Q(1, 3), Q(2, 5), Q(49, 100)):
        count += first_split(2, [0, 1, 1, 2, 3], [0, 2, 3, 2, 3],
                             [1, t, t, 1 - t, 1 - t], 2 * (1 - t))
    print(f'Obstructions: {count} outer assignments; all seven exact minima agree.')


if __name__ == '__main__':
    inventory()
    prices()
    orders()
    witnesses()
