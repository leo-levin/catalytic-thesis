#import "../preamble.typ": *

= Probably-Catalytic Logspace <sec:pcl>
In catalytic computation @BCKLS14, a space-bounded machine has, in addition to its work tape, a large catalytic tape with arbitrary initial contents, which it must restore exactly before halting. Despite this constraint, the catalytic tape adds power. For example, catalytic logspace ($CL$) contains $sans("TC")^1$ @BCKLS14[Thm. 3], and so contains problems not known to be in logspace.

A natural question then is how much of this added power depends on the catalytic tape being restored exactly. Koucký, Mertz, and Sami (KMS) study this question via a few classes that can be organized along two axes @KMS26. The first axis is the type of failure: the catalytic tape is either destroyed (with low probability), or the expected number of unrestored bits is bounded. The second axis is what failure is measured over: either the machine's random bits or the initial contents of the catalytic tape. Of the resulting four possible combinations, KMS define only three:

#figure(
  table(
    columns: 3,
    align: left + horizon,
    inset: 7pt,
    stroke: 0.5pt + fg,
    table.header([], [*Randomness*], [*Cat. Tape Contents*]),
    [*Destroy tape*], $BPCSPACE$, [#line(length: 25%)],
    [*Expected unrestored*], $ERandCSPACE$, $ECatCSPACE$,
  ),
  caption: [Robust catalytic classes @KMS26],
) <tab:robust>

- $BPCSPACE$: randomized with bounded error. May destroy the tape with small probability over the random bits.
- $ERandCSPACE$: randomized with bounded error. The number of unrestored bits is bounded in expectation over random bits.
- $ECatCSPACE$: deterministic machines that always answer correctly. The number of unrestored bits is bounded in expectation over the tape's initial contents.

These three classes, KMS suggest, "seem to capture all remaining natural models of resetting error," and further combinations are expected to "collapse to one of [their] clusters." Yet machines of the fourth kind appear implicitly in their own work. The proof of their Thm 38 builds a machine that always answers correctly, restores the catalytic tape on most initial contents, and may destroy it on the rest. To complete the table, we define this class. It consists of the languages decidable by deterministic catalytic machines that always answer correctly and, on every input, restore the catalytic tape exactly on at least a $1 - delta$ fraction of initial contents. On the remaining contents, the tape may be destroyed. We call this class $PP_CAT#CSPACE;(s, c, delta)$, for _probably_ catalytic space, since a uniformly random initial tape fails to be restored with probability at most $delta$.

$PP_CAT#CSPACE$ likely collapses, much as KMS expect for variants beyond their three clusters. Which class it collapses to, however, depends on $delta$. When $delta = 0$, the tape must always be restored, so $PP_CAT#CSPACE;(s, c, 0) = #CSPACE;(s, c)$. When $delta = 1$, it never needs to be restored, so $PP_CAT#CSPACE;(s, c, 1) = #DSPACE;(O(s + c))$. Thus $delta$ is a parameter, running from pure catalytic space to ordinary space. At what point do larger values of $delta$ start to add power beyond $CSPACE$?

We show that $PP_CAT#CL;[delta]$, the logspace version of $PP_CAT#CSPACE$, is contained in $ZPP$ whenever $delta <= 1 - 1/"poly"(n)$, the same upper bound known for $CL$ @BCKLS14[Thm. 5]. Extending this bound to $delta = 1 - n^(-log n)$, or lowering it to $Ps$, would resolve open problems. However, $PP_CAT#CL$ may gain power beyond $CL$ for much smaller values of $delta$. Already at $delta = 2^(-n)$, $PP_CAT#CL;[delta]$ contains $ZP^*#CLP$, a zero-error randomized class known to contain $CL$, so $PP_CAT#CL$ offers a new route to the open question of whether $CL = ZP^*#CLP$ @KMS26.

== Preliminaries
We first fix the catalytic model, then define $PP_CAT#CSPACE$, which relaxes its requirement that the catalytic tape be restored exactly.

#definition[
  A _catalytic Turing machine_ $mM$ is a deterministic Turing machine with a read-only input tape, a read-write work tape of $s(n)$ cells, and a read-write catalytic tape of $c(n)$ cells, where the work and catalytic tapes are over the alphabet ${0,1}$. On input $x in {0,1}^n$, the catalytic tape begins with arbitrary contents $tau in {0,1}^(c(n))$.
]

We write $mM^tau (x)$ both for the computation of $mM$ on input $x$ with initial catalytic tape $tau$ and for its output. We say $tau$ is _restored_ (by $mM$ on $x$) if the catalytic tape again holds $tau$ when $mM^tau (x)$ halts.

Catalytic space classes place two requirements on catalytic Turing machines. On any initial tape $tau$, the machine must answer correctly and restore $tau$ exactly.

#definition[
  A language $L$ is in $#CSPACE;(s, c)$ if there is a catalytic machine $mM$ with $s(n)$ work space and $c(n)$ catalytic space such that for every $x in {0,1}^n$ and every $tau in {0,1}^(c(n))$:
  - $mM^tau (x)$ halts and $mM^tau (x) = L(x)$, and
  - $tau$ is restored.

  Catalytic logspace is $CL = #CSPACE;(O(log n), "poly"(n))$.
]

We call $CSPACE$ and $CL$ _pure_ catalytic classes. $PP_CAT#CSPACE$ keeps the first requirement but relaxes the second, allowing the machine to destroy its catalytic tape on up to a $delta$ fraction of initial tapes. In this respect, $PP_CAT#CSPACE$ resembles $ECatCSPACE$ and differs from $BPCSPACE$ and $ERandCSPACE$, both of which allow incorrect answers.

#definition[
  Let $delta : NN -> [0,1]$. A language $L$ is in $PP_CAT#CSPACE;(s, c, delta)$ if there is a catalytic machine $mM$ with $s(n)$ work space and $c(n)$ catalytic space such that for every input $x in {0,1}^n$:
  + $mM^tau (x)$ halts and $mM^tau (x) = L(x)$ for every $tau in {0,1}^(c(n))$, and
  + at most $delta(n) dot 2^(c(n))$ tapes $tau in {0,1}^(c(n))$ are not restored.

  We write $PP_CAT#CL;[delta] = PP_CAT#CSPACE;(O(log n), "poly"(n), delta)$.
] <def:pcspace>

For a fixed input $x$, we call an initial tape $tau$ _good_ if it is restored, and _bad_ otherwise. By condition 2, a uniformly random $tau in {0,1}^(c(n))$ is good with probability at least $1 - delta(n)$. On bad tapes, the final catalytic contents are unrestricted. If $delta(n) < 2^(-c(n))$, then condition 2 allows fewer than one bad tape, so every tape is good and $PP_CAT#CSPACE;(s, c, delta) = #CSPACE;(s, c)$.

== Results
A $PP_CAT#CSPACE$ machine may fail to restore up to a $delta$ fraction of its catalytic tapes, so it is natural to ask whether this freedom buys real power. In fact, it buys little power: as long as at least a $2^(-O(s))$ fraction of tapes is restored, the machine can be simulated by a zero-error randomized algorithm running in time $2^(O(s))$.

#theorem[
  Let $s, c, delta$ satisfy:
  #set enum(numbering: "(1)")
  + $s := s(n) >= log n$
  + $c := c(n) <= 2^(O(s))$
  + $delta$ is such that $1 - delta(n) >= 2^(-O(s))$

  Then $PP_CAT#CSPACE;(s, c, delta) subs #ZPTIME;(2^(O(s)))$.
] <thm:main>

#proof[
  We largely follow the proof of @BCKLS14[Thm. 5]. Let $L in PP_CAT#CSPACE;(s, c, delta)$ be decided by a machine $mM$, and fix $x in {0,1}^n$. For $tau in {0,1}^c$, let the _runtime_ $T(tau)$ be the number of steps $mM^tau (x)$ takes before halting, and let $V_tau$ be the set of configurations it visits. Let
  $
    G = {tau in {0,1}^c : tau "is restored"}
  $
  be the set of good tapes for $x$. By condition 2 of @def:pcspace, $abs(G) >= (1 - delta) 2^c$.

  Since $mM$ is always correct, running $mM^tau (x)$ on a random $tau$ never errs. However, the risk is that $mM^tau (x)$ may run too long. To control this risk, we show that $PP_tau [T(tau) <= 2^(O(s))] >= 2^(-O(s))$, so $2^(O(s))$ trials give a $#ZPTIME;(2^(O(s)))$ machine. The bound rests on the fact that computations on different good tapes never share a configuration. The good tapes must therefore split $mM$'s configurations among themselves, leaving only $2^(O(s))$ configurations per good tape on average, which bounds the average runtime on a good tape. Markov's inequality then shows at least half the good tapes are fast enough for the $ZPTIME$ bound.

  We first bound the number of configurations $N$ that $mM$ has on input $x$. A configuration of $mM$ consists of a state $q in Q$, the catalytic and work tape contents, and the positions of the input, work, and catalytic tape heads. Thus, $mM$ has at most
  $
    N := abs(Q) dot 2^c dot 2^s dot n dot s dot c
  $
  possible configurations on $x$. Each factor is small except $2^c$: $abs(Q)$ is constant, $n <= 2^s$ by hypothesis (1), $c <= 2^(O(s))$ by hypothesis (2), and $s <= 2^s$ for all $s$. Therefore, writing $p = abs(Q) dot 2^s dot n dot s dot c = 2^(O(s))$, the total number of configurations of $mM$ on $x$ is at most $N = p dot 2^c$.

  Because $mM$ is deterministic, $V_tau inter V_(tau') = emptyset$ for distinct $tau, tau' in G$. Let $tau, tau' in G$ and suppose $sigma in V_tau inter V_(tau')$. The two computations are then identical from $sigma$ onward, so they halt with the same catalytic contents. Since both $tau$ and $tau'$ are good, these contents are both $tau$ and $tau'$, so $tau = tau'$.

  We now bound the average runtime on a good tape. Because $mM$ is deterministic and always halts, no computation of $mM$ ever repeats a configuration, so $T(tau) <= abs(V_tau)$. Since the $V_tau$ for $tau in G$ are disjoint,
  $
    sum_(tau in G) T(tau) <= sum_(tau in G) abs(V_tau) = abs(union.big_(tau in G) V_tau) <= N.
  $
  Dividing by $abs(G) >= (1 - delta) dot 2^c$, the average runtime on a good tape is
  $
    1/abs(G) sum_(tau in G) T(tau) <= N / abs(G) <= (p dot 2^c) / ((1 - delta) dot 2^c) = p / (1 - delta).
  $
  Let $A := p / (1 - delta)$, so $A$ bounds the average runtime on a good tape. Since $p = 2^(O(s))$ and, by hypothesis (3), $(1 - delta)^(-1) = 2^(O(s))$, we have that $A = 2^(O(s))$.

  Call a good tape _fast_ if $T(tau) < 2A$, and let $S = {tau in G : T(tau) >= 2A}$ be the good tapes that are not fast. By Markov's inequality,
  $
    2A dot abs(S) <= sum_(tau in S) T(tau) <= sum_(tau in G) T(tau) <= A dot abs(G).
  $
  So $abs(S) <= abs(G)/2$, and the fast tapes $G setminus S$ make up at least half of $G$. Hence, by hypothesis (3),
  $
    PP_tau [tau in G setminus S] = abs(G setminus S) / 2^c >= abs(G) / 2^(c+1) >= (1 - delta)/2 >= 2^(-O(s)).
  $

  Finally, we define a probabilistic machine $rR$ that decides $L$ in $#ZPTIME;(2^(O(s)))$. It runs $mM$ on up to $m = ceil(2/(1 - delta))$ random initial catalytic tapes, and outputs $bot$ if $mM$ does not halt quickly on any of them:

  \

  #pseudo(name: $rR(x)$)[
    + *Repeat* $m$ times:
      + #line-label(<line:choose>) Choose $tau in {0,1}^c$ uniformly at random
      + Simulate $mM^tau (x)$ for up to $2A$ steps:
        + *If* $mM$ halts within $2A$ steps: *return* $mM^tau (x)$
    + *Return* $bot$
  ]

  For $rR$ to witness $L in #ZPTIME;(2^(O(s)))$, it must:
  #[
    #set enum(numbering: "(i)")
    + never err: $rR(x) in {L(x), bot}$ on every sequence of random bits;
    + $PP[rR(x) = bot] <= 1/2$; and
    + run in time $2^(O(s))$ on every sequence of random bits.
  ]

  For (i), if $rR(x) != bot$, then $rR(x) = mM^tau (x) = L(x)$ for some $tau$. For (ii), $rR(x) = bot$ only if no $tau$ chosen on @line:choose[line] lies in $G setminus S$. The $m$ choices are independent, so since $m >= 2/(1 - delta)$,
  $
    PP[rR(x) = bot] <= (1 - (1 - delta)/2)^m <= e^(-m(1 - delta)/2) <= e^(-1) <= 1/2.
  $
  It remains to show (iii). Each trial takes $O(c)$ time to write $tau$ and $2A dot 2^(O(s))$ time to simulate $2A$ steps of $mM$, since each step can be simulated in time polynomial in $n + s + c = 2^(O(s))$. Over all $m$ trials, the total running time of $rR$ is
  $
    m dot (O(c) + 2A dot 2^(O(s))).
  $
  This is $2^(O(s))$, since $c = 2^(O(s))$ by hypothesis (2), $m = 2^(O(s))$ by hypothesis (3), and $A = 2^(O(s))$. Therefore, $L in #ZPTIME;(2^(O(s)))$. Since $L$ was arbitrary, the theorem follows.
]

A case of great interest in catalytic computing is catalytic logspace, where $s = O(log n)$ and $c = "poly"(n)$. Here, @thm:main gives:

#corollary[
  For every $delta$ satisfying $1 - delta(n) >= 1/"poly"(n)$, $PP_CAT#CL;[delta] subs ZPP$.
] <cor:zpp>

#proof[
  Let $L in PP_CAT#CL;[delta]$ be decided by a machine with $s = O(log n)$ workspace and $c = "poly"(n)$ catalytic space. Without loss of generality $s >= log n$. Then hypothesis (1) of @thm:main holds. Hypothesis (2) holds because $c = "poly"(n) = 2^(O(log n))$, and hypothesis (3) holds because $1/"poly"(n) = 2^(-O(log n))$. @thm:main then gives
  $
    L in #ZPTIME;(2^(O(log n))) = #ZPTIME;("poly"(n)) = ZPP.
  $
  Since $L$ was arbitrary, $PP_CAT#CL;[delta] subs ZPP$.
]

Since $CL subs PP_CAT#CL;[delta]$ for every $delta$, @cor:zpp places $PP_CAT#CL$ between $CL$ and $ZPP$ whenever $1 - delta(n) >= 1/"poly"(n)$.

== Barriers and Open Questions
By @cor:zpp, both $PP_CAT#CL;[delta]$ and $CL$ are contained in $ZPP$ whenever $1 - delta(n) >= 1/"poly"(n)$, so the $ZPP$ upper bound for $CL$ survives relaxing exact restoration. A $PP_CAT#CL$ machine may destroy its catalytic tape on all but a $1/"poly"(n)$ fraction of initial tapes, and it can still be simulated in $ZPP$. @cor:zpp could be strengthened in two ways. It could be extended to larger $delta$ (i.e. even fewer tapes restored), or its upper bound could be lowered from $ZPP$ to $Ps$. Either improvement would resolve an open problem.

As $delta$ grows, a $PP_CAT#CL$ machine needs to restore fewer of its initial tapes, so it can treat more of its catalytic tape as ordinary workspace. This lets $PP_CAT#CL;[delta]$ contain space-bounded classes that are not known to be in $ZPP$.

#lemma[
  Let $k = k(n) <= "poly"(n)$ be computable in logspace. Then $#DSPACE;(k) subs PP_CAT#CL;[1 - 2^(-k)]$.
] <lem:dspace>

#sketch[
  A $PP_CAT#CL$ machine erases the first $k$ bits of its catalytic tape to $0^k$, simulates the $#DSPACE;(k)$ machine on them, and resets them to $0^k$ before halting, leaving the rest of the catalytic tape untouched. It thus restores exactly the $2^(-k)$ fraction of tapes that began with $0^k$.
]

Taking $k = log^2 n$ gives $#DSPACE;(log^2 n) subs PP_CAT#CL;[1 - 2^(-log^2 n)]$. Since $2^(-log^2 n) = n^(-log n)$ is only slightly smaller than $1/"poly"(n)$, @cor:zpp cannot be extended even this far without placing $#DSPACE;(log^2 n)$ inside $ZPP$, which is open. If for every polynomial $q$, $1 - delta(n) <= 2^(-q(n))$ for all large $n$, then @lem:dspace gives $PSPACE subs PP_CAT#CL;[delta]$, handling the finitely many shorter inputs by table lookup. This is as large as $PP_CAT#CL;[delta]$ can get, since running a $PP_CAT#CL;[delta]$ machine on the all-zero tape takes only polynomial space.

Lowering the upper bound in @cor:zpp from $ZPP$ to $Ps$ would also resolve an open problem. Since $CL subs PP_CAT#CL;[delta]$ for every $delta$, it would prove $CL subs Ps$.

For small $delta$, the question is not how tightly $PP_CAT#CL;[delta]$ can be bounded from above, but whether relaxing exact restoration adds any power beyond $CL$. Already at $delta = 2^(-n)$, $PP_CAT#CL;[delta]$ contains $ZP^*#CLP$, the class of languages decided by zero-error probabilistic catalytic logspace machines in polynomial time with two-way access to their random bits. KMS show that $CL subs ZP^*#CLP$, but whether the two classes are equal is open.

#lemma[
  $ZP^*#CLP subs PP_CAT#CL;[2^(-n)]$.
] <lem:zp>

#sketch[
  By @KMS26[Thm. 40], $ZP^*#CLP = ZP_CAT#CLP$, where a $ZP_CAT#CLP$ machine always restores its tape, outputs $bot$ on at most half of initial tapes, and answers correctly otherwise. Adapting the proof of their Theorem 38, a $PP_CAT#CL$ machine can run such a machine on $n$ separate segments of its tape and output the first answer. If all $n$ runs output $bot$, which happens on at most a $2^(-n)$ fraction of initial tapes, it erases one segment and searches it for contents on which the $ZP_CAT#CLP$ machine answers. In this case, the catalytic tape is destroyed.
]

#corollary[
  If $PP_CAT#CL;[2^(-n)] = CL$, then $CL = ZP^*#CLP$.
] <cor:cl>

#proof[
  By @KMS26[Thms 39–40], $CL subs ZP^*#CLP$. By @lem:zp, $ZP^*#CLP subs PP_CAT#CL;[2^(-n)] = CL$ by assumption. Therefore, $ZP^*#CLP subs CL$ and $CL subs ZP^*#CLP$, so $CL = ZP^*#CLP$.
]

By @cor:cl, whether $PP_CAT#CL$ gains power beyond $CL$ for small values of $delta$ is tied to whether $CL = ZP^*#CLP$. KMS note that proving $CL = ZP^*#CLP$ would yield novel derandomizations. Showing $PP_CAT#CL;[2^(-n)] = CL$ would be one route to these results. At the other extreme, if for every polynomial $q$, $delta(n) < 2^(-q(n))$ for all large $n$, then $delta(n) < 2^(-c(n))$ for large $n$ whenever $c(n) = "poly"(n)$, so $PP_CAT#CL;[delta] = CL$, again handling shorter inputs by table lookup. Across the full range of $delta$, then:

#let tick(lbl) = (align(right, lbl), grid.cell(colspan: 2, line(length: 100%, stroke: 0.8pt + fg)), [])
#let region(body) = ([], [], [], pad(left: 1em, y: 0.6em, body))

#figure(
  grid(
    columns: (auto, 5pt, 5pt, auto),
    align: (right + horizon, horizon, horizon, left + horizon),
    column-gutter: 0pt,
    row-gutter: 0pt,
    grid.vline(x: 2, stroke: 0.8pt + fg),
    ..tick($delta = 1$),
    ..region($PP_CAT#CL;[delta] = PSPACE$),
    ..tick($1 - 2^(-"poly"(n))$),
    ..region($#DSPACE;(k) subs PP_CAT#CL;[delta] subs PSPACE$),
    ..tick($1 - 1/"poly"(n)$),
    ..region($ZP^*#CLP subs PP_CAT#CL;[delta] subs ZPP$),
    ..tick($2^(-n)$),
    ..region($CL subs PP_CAT#CL;[delta] subs ZPP$),
    ..tick($2^(-"poly"(n))$),
    ..region($PP_CAT#CL;[delta] = CL$),
    ..tick($delta = 0$),
  ),
  caption: [Known bounds on $PP_CAT#CL;[delta]$. In the second region from the top, $delta = 1 - 2^(-k)$.],
) <fig:bounds>

@cor:zpp and @lem:zp together show that relaxing restoration as far as $delta = 1 - 1/"poly"(n)$ keeps $PP_CAT#CL;[delta]$ within $ZPP$, while relaxing it only as far as $delta = 2^(-n)$ already lets $PP_CAT#CL;[delta]$ contain $ZP^*#CLP$. Exact restoration is therefore not what places $CL$ inside of $ZPP$, though it may be what prevents $CL$ from containing $ZP^*#CLP$.
