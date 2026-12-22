# Prefix expansion and local ranks in recursive multirate Clos networks

## 1. Problem and conventions

An external port has budget one. A request has a source, a destination and one positive
rate. The sum of rates incident with each external port is at most one. Requests are
indexed, so two otherwise equal demands need not have the same path. A request may not
be split. Rearrangeability means that a simultaneous routing exists; it does not promise
that an arbitrary previous routing can be kept. Section 7 gives a separate extension
result that does keep previously installed paths.

Consider a finite sequence of pairs of stages, numbered from the outside. Pair `l` has
outer radix $n_l$ and $m_l$ middle subnetworks. The input and output sides of this pair
have the same parameters. The innermost crossbar has size $h$. There are $2k+1$ stages
and $N=h\prod_{l<k} n_l$ ports on either side. Use positive integers throughout; in
particular the results apply to radices at least two. Write

$$
 U_t=\prod_{l<t} n_l,\qquad M_t=\prod_{l<t} m_l,\qquad U_0=M_0=1.
$$

For each request $e$ choose $c_l(e)\in\{0,\ldots,m_l-1\}$. Write $p_t(e)$ for its first
$t$ choices. On a side whose external port function is $x$, the **link** at depth
$t=l+1$ with coordinates $(a,p)$ is used by exactly the requests satisfying

$$
 \lfloor x(e)/U_t\rfloor=a,\qquad p_t(e)=p.
$$

In particular the last member of $p$ is the current middle choice. The same $c_l(e)$
are used on the two sides. A fixed earlier prefix and the next quotient identify a
switch; its traffic comes from at most $n_l$ previous ports. No link constraint is added
at the central crossbar: its incident links are already counted by the final pair.

[Profile](MultirateClos/Profile.lean) uses a dependent function for the choices. The
original [Model](MultirateClos/Model.lean) instead records a switch prefix and a separate
last color. [Symmetric](MultirateClos/Symmetric.lean) identifies these link sets exactly
when $n_l=m_l=h=n$. The general predicate is `ProfileNonblocking n m inner B S`; `B` is
an upper bound on each rate, and `S` is internal link capacity. Bounds are rational.
Section 10 explains the equivalence for arbitrary real demands.

The symmetric network with a strict lower rate cutoff is `FixedAbove k n θ S`, which
quantifies over every family with $\theta<v\le1$ and unit port budgets, for an arbitrary
rational $\theta$. For $\theta\ge0$ these are positive-rate demands, as above. For
$\theta<0$ the formal predicate is a signed-rate extension: zero and negative rates are
permitted, and a negative rate can offset positive ones in port budgets and link loads.
`NonblockingAbove` and the field version `FieldFixed` use the same convention. Results
stated for every cutoff, such as `four_port_cutoff_iff`, therefore cover this extension;
at $\theta=0$ they are statements about rates in $(0,1]$.

### Principal conclusions

* For $m_l\ge n_l$ and $B=1$, the common capacity **$81/25$** suffices. Neither the
  number of pairs nor their individual radices occur in the constant.
* For arbitrary profiles, the reciprocal prefix expansion $U_t/M_t$ is necessary.
  A common finite upper bound on those reciprocals is also sufficient for some common
  speedup. It determines the uniform small-rate criterion exactly.
* With $3m_l\ge8n_l$ at every pair, **unit capacity** suffices even for $B=1$.
  There are also sufficient conditions requiring expansion only at the outside, or
  allowing local contractions.
* No speedup below $3/2$ works for the entire symmetric family. Above a strict lower
  rate cutoff of $1/3$, that constant is exact. The symmetric four-port network has
  exact capacity $4/3$ even without a lower cutoff.

The gap for unrestricted rates is not closed. In particular, statements about a strict
**lower** cutoff are not statements about an upper bound on the rate.

### Relation to earlier work

With three stages ($k=1$), unit internal capacity is the classical multirate
rearrangeability problem, equivalently a weighted bipartite edge coloring. Chung and Ross
conjectured that $2n-1$ middle switches suffice. Published upper bounds include
$41n/16+O(1)$ by Du, Gao, Hwang and Kim, who also extend their result to multistage
networks, $2.5480n+o(n)$ by Correa and Goemans, and $\lceil 2.2223n\rceil$ by Khan and
Singh. A three-stage bound at unit capacity applies level by level, because a valid outer
coloring leaves every middle subnetwork with port loads at most one. Hence per-level space
$m_l\ge\lceil 2.2223\,n_l\rceil$ already gives unit capacity at every depth, and
`unit_capacity_all_rates` ($3m_l\ge8n_l$) is weaker than this consequence of known results.
It is kept because its proof here is short and self-contained.

Turner and Melen record the three-stage condition $S\ge B+(n-B)/m$ for maximum rate $B$.
At $S=1$ it is the three-stage case of `unit_capacity_local`, whose multilevel form follows
level by level in the same way; `unit_capacity_half` is its case $B\le1/2$. The extension
argument of Section 7 is the classical strictly nonblocking count, applied recursively while
installed paths are kept. For $m=n$, the earlier bound of Melen and Turner grows
logarithmically with the number of stages, so it is better than the linear
`fixed_depth_bound` at large depth. Composing three-stage speedup bounds level by level
multiplies the capacities and gives no depth-independent constant; the constant here comes
from keeping cumulative ceilings across all levels. No systematic literature search was made
for the individual lemmas, and no novelty or priority is claimed for them.

## 2. Arbitrary intervals versus the cells actually needed

### The two-boundary argument

Given two linear orders of a finite set and a positive integer $m$, pad at the end and
divide each order into blocks of $m$. The two block partitions form the vertices of a
regular bipartite multigraph, with one edge per item. For any collection of left blocks,
count its edges to see that the neighborhood has at least as many blocks. Hall's theorem
extracts a perfect matching; delete it and repeat. The resulting coloring puts each color
once in each block, on both sides.

Suppose a segment contains $b$ items of a specified color. If $b\ge2$, the first and last
such items are distinct, and each of the other $b-2$ hits belongs to a distinct full block
inside the segment. Thus for segment size $s$,

$$
 (b-2)_+ m\le (s-2)_+,\qquad z_+=\max(z,0).
$$

When we refine an earlier color prefix, restrict both orders to that prefix. The
intersection of a segment with the prefix is still a segment in the restricted order.
Multiplying the one-step inequalities gives $(b_t-2)_+ M_t\le(s-2)_+$ for **all**
segments and all prefixes, with varying multiplicities. No series of accumulated
rounding errors occurs. This is `shifted_segment_prefixes` in
[Segments](MultirateClos/Segments.lean), using [Blocks](MultirateClos/Blocks.lean) and
[Balance](MultirateClos/Balance.lean). The earlier constant-radix argument is preserved in
[Prefix](MultirateClos/Prefix.lean) and [Speedup](MultirateClos/Speedup.lean).

### Why simply changing the shift is wrong

There are two different meanings of “one extra item.” The weak inequality is
$b\le s/m+1$. An exact ceiling is $b\le\lceil s/m\rceil$; these differ when $m$ divides
$s$. At $m=2$ the two-boundary argument implies the weak inequality, including the
trivial cases of length zero and one. Exact ceilings already fail for the orders `012`
and `021`: every pair is adjacent in one of them, so all three items would need different
colors.

The weak inequality itself fails at $m=3$. The consecutive pairs of `0123` and `2031`
cover all six pairs, forcing two hits in a segment of size two. For $m\ge4$, cut a circle
of $m+1$ items at two opposite positions. Any repeated color occurs twice in some
segment of size at most $\lfloor(m+1)/2\rfloor+1<m$. This proves
`weak_discrepancy_exact`: the weak property for all pairs of orders holds precisely for
positive palette sizes at most two. See [OrderLimits](MultirateClos/OrderLimits.lean).

The network does **not** need arbitrary segments. On each side, its aligned quotient
cells are nested or disjoint because each stride divides every later stride. This is the
extra structure used below.

## 3. Simultaneous rounding on two trees

Call a finite family of sets *laminar* if two intersecting sets are comparable under
inclusion. There are no restrictions on how the two different families intersect.

**Equitable coloring theorem.** For any positive integer $m$ and two laminar families
on the same finite ground set there is an $m$-coloring for which any two color counts
in any cell of either family differ by at most one.

**Bisection.** For one family, as long as possible pair two remaining items in an
inclusion-minimal cell that contains at least two. If no such cell remains, pair
arbitrarily. Whenever a cell still has at least two items, the next pair is either wholly
inside or wholly outside: otherwise comparability and minimality would be contradicted.
Only its last remaining item can be paired across its boundary. Use dummy copies to make
the ground set even, with no dummy in a constrained cell. Perform this procedure
separately for the two families. The two regular partitions into pairs admit a common
proper two-coloring by Section 2. Every cell is balanced up to its one possible leftover.
The same argument works on any subset by intersection. See [Pairing](MultirateClos/Pairing.lean).

**Any number of colors.** Minimize the integer potential

$$
 \sum_{C}\sum_{j=0}^{m-1} |C\cap c^{-1}(j)|^2
$$

over all colorings. If two colors differ by at least two on a cell, bisect their union
afresh on both families. On every cell the sum of their two counts is fixed, and the
sum of their squares is minimized by a balanced split. It strictly decreases on the
witness cell. This contradicts minimality. Equivalently one may start anywhere and
repeat the improving operation until it stops. The formal proof in
[Laminar](MultirateClos/Laminar.lean) establishes existence, not a running-time bound.

**Composition.** A useful integer formulation of the ceiling is

$$
 s\le m a\quad\Longrightarrow\quad b\le a \quad\text{for every integer }a\ge0.
$$

Indeed, if one color exceeded $a$, every other color would have at least $a$ items.
At each level bisect or multicolor independently within each parent path, now using
$m_l$ colors. A cell that remains constrained through level $t-1$ has at most
$\lceil s/M_t\rceil$ requests on any one path. This also follows immediately by
propagating the integer implication backwards from the desired budget $a$. It implies
$(b_t-z)_+ M_t\le(s-z)_+$ for every positive integer $z$, in particular both 1 and 2.

The two families may change at every level. In particular, on each side one may first
partition requests by a label, and use quotient cells **within** labels. Labels need not
agree between the two ends. This is `route_cells` in [Cells](MultirateClos/Cells.lean),
built on [Refinement](MultirateClos/Refinement.lean). The compared statement
`two_label_discrepancy` records its shifted form with labels `w` at the inputs and `v` at
the outputs chosen independently. `heterogeneous_discrepancy` is the shared-label
specialization `w = v`.

## 4. Space, speed and the fluid limit

Fix $0<q<1$. Round each rate $v$ up to a label price $w_i=Bq^i$ where $q w_i<v\le w_i$.
On a link at depth $t$, let $s_i$ be the number of label-$i$ requests in the associated
external quotient block, before path filtering. The block contains at most $U_t$ ports
and hence has mass at most $U_t$. By the preceding theorem, the load on the link is at most

$$
 \sum_i w_i\left(\frac{s_i}{M_t}+1\right)
 \le \frac{U_t}{M_t q}+\frac{B}{1-q}.
$$

Only finitely many labels occur. The geometric sum is bounded on a finite initial
segment; neither a completion nor a limit argument is needed. If $M_t\ge\alpha U_t$
for every nonempty prefix, the bound is $1/(\alpha q)+B/(1-q)$. This implies the
two-boundary expression $1/\alpha/q+2B/(1-q)$ as well. The per-stage assumption
$m_l\ge\alpha n_l$ suffices when $\alpha\ge1$.

A convenient optimized form uses any rational $u>0$ satisfying $B\le\alpha u^2$.
Substitute $q=1/(1+\alpha u)$ to obtain

$$
 S\le 1/\alpha+B+2u.
$$

At non-contraction take $u=\min(1,\varepsilon/3)$ and $\delta=u^2$. Every rate cap
$0<B\le\delta$ works at $1+\varepsilon$, independently of depth and of all radices.
For $B<1$, taking $u=(1-B)/3$ and any integer $C>1/u^2$ gives unit capacity at
prefix expansion $C$. The particular pair $q=1/2,\alpha=4$ already allows $B\le1/4$.
See [Geometric](MultirateClos/Geometric.lean) and [Expansion](MultirateClos/Expansion.lean).

### Converse and exact family criteria

Take the first $U_t$ external inputs and their corresponding outputs. At each port
put $D$ parallel connections of rate $1/D$ to the corresponding port, choosing
$D>1/B$. At depth $t$ all this mass is in quotient zero, and there are at most $M_t$
paths. Consequently

$$
 U_t\le M_t S.
$$

This proves `prefix_cut_necessary` for every positive cap, however small. In particular,
for any $\alpha<1$ choose a sufficiently large integer $r$ so that
$\alpha(r+1)\le r$. Constant pairs $(n_l,m_l)=(r+1,r)$ satisfy the per-stage inequality,
but their final cut requires $S\ge((r+1)/r)^k$. No depth-independent proposed constant
survives. A single local contraction is not by itself fatal: for example the profile
$(2,4),(4,2)$ has prefix ratios $2,1$.

For **any** family of valid profiles, `uniform_speedup_iff` says a common finite speedup
exists exactly when the prefix expansion ratios are uniformly bounded away from zero.
Necessity uses the cut, and sufficiency uses the geometric estimate with $q=1/2$.
For $C>0$, `uniform_fluid_iff` says that a family admits $C+\varepsilon$ uniformly at
some sufficiently small positive rate cap for every $\varepsilon>0$ exactly when
$U_t\le C M_t$ throughout the family. For necessity choose half the positive gap to
any violating cut. For sufficiency use $\alpha=1/C$, $u=\varepsilon/3$ and
$\delta=\min(1,u,\alpha u^2)$. See [Cuts](MultirateClos/Cuts.lean) and
[Family](MultirateClos/Family.lean).

## 5. Joint local rank and global count control

At the split at level $l$ we no longer need the smaller, past quotient blocks. Keep
all future ones, including the current quotient, separately within each price label.
Inside each **current** cell add its subsets above every rate threshold. These subsets
are a chain, contained in a smallest remaining cell, so the family is still laminar.
All thresholds together define only finitely many distinct subsets.

Suppose at every external port there are at most $D$ requests of label $i$ above
threshold $b$. A switch receives at most $n_lD$ of them from its previous ports. If
$m_l\ge n_l$, the child ceiling is at most $D$ again. Thus these local rank bounds
propagate forever *in the same routing* as the cumulative label ceilings. This is the
`Ranked` invariant in [Ranks](MultirateClos/Ranks.lean). Imposing every threshold inside
every future cell would wrongly assume laminarity across crossing constraints.

For example, a port contains at most one rate above $1/2$, two above $1/3$, and in
general $j$ above $1/(j+1)$. With one label the $j$-th largest rate on a link is at most
$1/j$. If all rates exceed $1/(M+1)$ there are at most $M$ of them, giving the harmonic
bound $H_M$. [RateFloor](MultirateClos/RateFloor.lean) proves this by finite summation
of the threshold differences.

### Why independent strips leave slack

The original two-boundary estimate for the tail $B=1/2$ at $q=1/2$ is 4. The requests
above a half can be routed separately with at most one per link, giving 5 in total.
With exact laminar ceilings the unstripped estimate is already 4. The more useful step
is to **clip, not remove**, the heavy requests: charge $\min(v,1/3)$ geometrically and
keep all rates above a third in its top label. On each link the excess costs at most

$$
 (1-1/2)\cdot1+(1/2-1/3)\cdot2=5/6.
$$

Thus $1/q+(1/3)/(1-q)+5/6$ suffices. The rational upper ray with endpoint
$13/6+2/\sqrt 3$ follows by algebra without needing a square-root constant in the
statements. See [Harmonic](MultirateClos/Harmonic.lean). The next step improves the
accounting at the external ports themselves.

## 6. The five-row certificate for 3.24

### 6.1 Prices and local discounts

Set $q=24/35$. Let $P_0=1/3$, followed by decreasing prices with $P_{i+1}\le qP_i$.
The nominal charge of a request with final label $i$ is $P_i$. Its original class is the
first $i$ for which $P_{i+1}<v$; class zero also contains all rates above $P_0$.
For each side, at each port and each original class, discounts are selected independently.
The choice changes the accounting label, not the demand, endpoints or rate.

For a row $a=P_i$, $b=P_{i+1}$, choose $b\le y\le x\le qa$. Select a largest subset $T$
of the class at this port to move from price $a$ to price $b$. The subset must obey

| Threshold $\theta$ | $qa$ | $x$ | $y$ | $b$ |
| --- | ---: | ---: | ---: | ---: |
| Maximum number in $T$ strictly above $\theta$ | 0 | 1 | 2 | 3 |

The empty set qualifies. The certificate requires, for each column $(\theta,j)$ and
all integers $c\ge0$ with $c\theta<1$,

$$
 c(qa-\theta)\le j q(a-b). \tag{1}
$$

**Port accounting lemma.** In each original class, the total of $q$ times the final
prices is at most the true total rate.

If everyone is discounted, this follows from $qb\le b<v$. Otherwise take a minimum-rate
excluded item. Adding it violates some threshold $\theta$, at which precisely $j$ discount
slots are already used. Every excluded item has rate strictly above $\theta$. All items
at or below $\theta$ are therefore discounted and individually paid for. There are $c$
items strictly above $\theta$ in the class; their total is at most the port budget one,
so $c\theta<1$. Their scaled price is $cqa-jq(a-b)\le c\theta$ by (1). This proves the
lemma, including ties at a threshold. Summing over all classes and all ports in a quotient
block gives nominal mass at most $U_t/q$.

### 6.2 The table

The two population limits $D,E$ bound counts strictly above $x$ and $b$ respectively;
$E$ also bounds counts above $y$. The certificate checks $(D+1)x\ge1$, $(E+1)b\ge1$,
the threshold ordering, and (1) at counts $D,E,E$ for the last three thresholds. This
suffices because $qa-\theta\ge0$. The first threshold's inequality is immediate.

| $a$ | $b$ | $D$ | $E$ | $x$ | $y$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $1/3$ | $1/6$ | 4 | 5 | $1/5$ | $32/175$ |
| $1/6$ | $1/10$ | 9 | 9 | $172/1575$ | $164/1575$ |
| $1/10$ | $48/755$ | 15 | 15 | $1768/26425$ | $1724/26425$ |
| $48/755$ | $1/24$ | 23 | 23 | $26099/607775$ | $25702/607775$ |
| $1/24$ | $1/36$ | 35 | 35 | $104/3675$ | $103/3675$ |

One can reproduce the two middle thresholds as $x=q(a-(a-b)/D)$ and
$y=q(a-2(a-b)/E)$. Thereafter set $b=x=y=qa$ indefinitely; this is the geometric
remainder, not a truncation of the permitted rates. See [Prices](MultirateClos/Prices.lean)
and [Discount](MultirateClos/Discount.lean).

### 6.3 Paying a link

Apply the simultaneous rank and count construction to the **final** labels. For a
non-head class $i+1$, an item above its price $b$ could only have arrived by discount
from class $i$. The four rank constraints therefore hold per port, and hence per link.
The excess of actual rate above $b$ on a link is bounded by

$$
 3(y-b)+2(x-y)+(qa-x)=qa+x+y-3b.
$$

If the cell before path filtering contains $s$ items, at most $\lceil s/M_t\rceil$
arrive on one link. After adding the one ceiling error $b$, the link costs at most
$s b/M_t+qa+x+y-2b$. For the head, the ceiling error is $1/3$ and the excess is at most
$5/6$ by Section 5, giving an allowance $7/6$.

Let $A$ be the sum of the non-head allowances. The geometric remainder contributes
$q(1/36)/(1-q)$, and the five rows contribute $qa+x+y-2b$ each. In total,

$$
 A=\frac{1035653881}{1684752300}<\frac{123}{200}.
$$

The sum of the nominal terms is at most $U_t/(M_t q)\le1/q$. Thus at **every** link,

$$
 \text{load}\le\frac{35}{24}+\frac76+A
 =\frac{10916257337}{3369504600}<\frac{81}{25}.
$$

[PaidRouting](MultirateClos/PaidRouting.lean) proves the unrounded figure before the
shorter rational statement. There is no optimization oracle in this proof. Different
labels on the two sides create different trees, and the common coloring produces one
path per request, not independent paths for its ends.

## 7. Unit capacity and extension without rearrangement

### Per-level space

For a current switch pool of total rate $V$ and one of its children of load $W$, use a
single label and all current rate thresholds. At threshold $b$ the child count $t_b$
and parent count $s_b$ obey $m t_b\le s_b+(m-1)$. Integrating these finite step functions
between zero and $B$ gives $m W\le V+(m-1)B$. The proof in
[Weighted](MultirateClos/Weighted.lean) inducts on the finite set of breakpoints,
subtracting successive clipped sums rather than invoking measure theory.

More generally, any nonnegative sequence with $L_0\ge1$ and

$$
 n_l L_l+(m_l-1)B\le m_l L_{l+1}
$$

bounds every load by the corresponding $L_t$. At $L_t=1$, this gives `unit_capacity_local`.
In particular $m_l\ge2n_l-1$ suffices for $B\le1/2$. For the symmetric full-rate case
the same recurrence gives $1+k(1-1/n)$, useful for shallow networks.

### Strictly adding small requests

Consider any installed partial routing at unit capacity. A new request of rate $v$ can
use a color at a switch if its current load is at most $1-v$. If $n_l\le D(1-v)$,
fewer than $D$ colors are blocked at this switch: each blocked color carries strictly
more than $1-v$, while all together carry at most $n_l$. With $m_l\ge2D-1$ the two
sides have a common free color. Repeat inside the chosen subnetwork. No installed path
changes. Induction adds any number of such requests, assuming the combined demands are
externally admissible. See [Local](MultirateClos/Local.lean) and
[Strict](MultirateClos/Strict.lean).

### All rates up to one

Suppose $3m_l\ge8n_l$. First route the rates above $1/2$ in a palette of width $n_l$.
Their degree is at most one per port, so every link has at most one. In the remaining
palette of width $m_l-n_l\ge3n_l/2$, route the rates in $(1/4,1/2]$. Their external
degree is at most three, so exact cumulative ceilings give at most two per link. The
palettes are disjoint at the first split. Links deeper inside already have distinct
path prefixes, so color numbers there may be reused. Finally insert all remaining rates
at most $1/4$ by the preceding argument with $D=\lceil4n_l/3\rceil$. The stated space
factor implies both integer requirements. [Unit](MultirateClos/Unit.lean) retains the
slightly more precise rounded version as `unit_rounded`.

Two other useful constructions follow from [Palettes](MultirateClos/Palettes.lean) and
[Front](MultirateClos/Front.lean):

* With $m_0\ge7n_0$ and $m_l\ge n_l$ thereafter, dedicate $3n_0$ first choices to all
  rates above $1/4$ and $4n_0$ to the rest. Degree three gives at most one request per
  link in the former; the geometric estimate gives capacity one in the latter.
* If $M_t\ge8U_t$ for every nonempty prefix, split the first choices into floor and
  ceiling halves. The smaller share is at least $3/8$ because $m_0\ge8$; the larger
  is at least $1/2$. Reuse every later choice in each palette. Their cumulative
  expansions are at least three and four, respectively, even after local contractions.

These are sufficient conditions, not asserted to be minimum expansion factors.

## 8. A lower bound at each radix

The original five-request example is verified by finite kernel reduction in
[LowerBound](MultirateClos/LowerBound.lean). A different proof in
[RadixLower](MultirateClos/RadixLower.lean) uses only two input switches, radix $n\ge2$,
at most $n$ first choices and at least $2n+1$ external ports:

| Requests | Source ports | Destination ports | Rate |
| --- | --- | --- | ---: |
| $n$ units | $0,\dots,n-1$ | $1,\dots,n$ | 1 |
| $n-1$ units | $n,\dots,2n-2$ | $n+2,\dots,2n$ | 1 |
| two halves | both $2n-1$ | $0$ and $n+1$ | $1/2$ |

All destinations are distinct. Under capacity strictly less than $3/2$ no unit may
share a link with any other request. The first input switch uses every color; the
second must send both halves on the same remaining color. The first switch sends that
color to output switch 0 or 1, each of which also receives a half of that color. This is
a contradiction, regardless of later expansion.

Every fixed symmetric network except $(k,n)=(1,2)$ has enough ports. The witness
survives any strict cutoff below $1/2$. Combined with $H_2=3/2$ this also proves
`optimal_above_third`, so any example defeating $3/2$ must contain a rate **at most**
$1/3$. It does not follow that every such example defeats $3/2$.

## 9. Exact results for the four-port network and strict cutoffs

Partition the requests of the three-stage binary network into four cells according to
input and output switch. Each row and column has mass at most two. Cells of mass greater
than $4/3$ lie on one diagonal, possibly the off-diagonal. Use that diagonal for the first
color. In each chosen cell take the entire cell if it has mass below $2/3$; otherwise
choose a subset of mass between $2/3$ and $4/3$. A single sufficiently large item works,
or one may accumulate smaller items up to the first crossing of $2/3$. Give all remaining
items the second color. On every row and column the first color costs at most $4/3$;
the second either lost at least $2/3$ or is contained in an unchosen cell. This proves
the upper bound. For rates in $\{1/2,1\}$ the same procedure works with target one.

For a strict lower cutoff $1/3\le\theta<1/2$, round a rate above $1-\theta$ to one and
any other rate to $1/2$. The rounded instance is admissible: a large rate must be alone
on its port, and every port has degree at most two. The true rate is at most
$2(1-\theta)$ times the rounded rate, proving the improved upper bound.

For the converse, use sources $(0,1,1,2,3)$, destinations $(0,2,3,2,3)$ and rates
$(1,t,t,1-t,1-t)$ with $1/3\le t<1/2$. At capacity less than $2(1-t)$, both copies of
$t$ must avoid the unit's color, since $1+t\ge2(1-t)$. The two $1-t$ requests must
split. One therefore joins both copies of $t$ at the same output switch, a contradiction.
Taking $t=1/3$ gives exact capacity $4/3$ for unrestricted rates. For a strict cutoff
$\theta\ge1/3$ below $1/2$, take $t$ sufficiently close to $\theta$ from above.

See [Square](MultirateClos/Square.lean), [FourPorts](MultirateClos/FourPorts.lean)
and [Exact](MultirateClos/Exact.lean). In summary, the least capacity for rates in
$(\theta,1]$ is:

| Strict cutoff | Four ports, three stages | Other symmetric networks |
| --- | ---: | ---: |
| $0\le\theta<1/3$ | $4/3$ | at least $3/2$; general exact value not claimed |
| $1/3\le\theta<1/2$ | $2(1-\theta)$ | $3/2$ |
| $1/2\le\theta<1$ | $1$ | $1$ |

The four-port formula $\max(1,\min(4/3,2(1-\theta)))$ of `four_port_cutoff_iff` holds for
every $\theta<1$, including negative cutoffs. There the demands may have zero or negative
rates (Section 1). The upper-bound argument above uses only $v\le1$ and the port budgets,
so it applies unchanged, and the lower-bound instance has positive rates; the exact value
remains $4/3$. For the other symmetric networks the lower bound $3/2$ also persists at
negative cutoffs, since a larger demand class cannot lower the required capacity.

## 10. Field transfer and verification scope

For rational thresholds and capacities, testing rational rates is equivalent to testing
rates in an arbitrary Archimedean ordered field. To see the nontrivial direction, fix a
finite real-valued instance. For each subset of requests whose sum strictly exceeds the
link budget, approximate the rates from below by rationals closely enough to keep that
strict inequality and the strict lower rate cutoff. Such an approximation exists by
rational density and finite induction. Take pointwise maxima over the finitely many
subsets. Port budgets still hold, and **every** overloaded subset remains overloaded.
A routing of this rational instance works unchanged for the original instance. The
reverse implication uses the canonical embedding of the rationals. The proof in
[Transfer](MultirateClos/Transfer.lean) never needs to exchange limits and existential
choices of paths. It does not use positivity of the rates: with a negative cutoff the same
approximation from below preserves signed port and link sums, so `fixed_field_iff` covers
the signed-rate range of Section 1 as well.

The formal results are the statements in [Challenge.lean](Challenge.lean), proved in
[Solution.lean](Solution.lean). These entry modules do not import each other. All 41
statements are checked by Comparator. The auxiliary [finite checks](scripts/check-finite.py)
recompute the price inequalities and exhaust small coloring and load examples; they do
not certify the universal quantifiers. No claim of historical priority, an optimal
unrestricted constant, or an optimal space factor is needed for these results.
