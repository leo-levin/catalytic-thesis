#import "../preamble.typ": *

#note[There is too much notation in this section I need to pare it down a _lot_.]


== Reversibility

#definition[ A _catalytic Turing machine_ $mM$ with work space $s$ and catalytic space $c$ is a deterministic Turing machine with a read-only input tape, a work tape of $s(n)$ bits initially blank, and a catalytic tape of $c(n)$ bits that initially holds an arbitrary string $tau in {0,1}^(c(n))$. Each halting state of $mM$ is labeled with an output bit. If $mM$ halts on input $x$ with initial catalytic tape $tau$, we write $mM^tau (x)$ for its output and $C_mM (x, tau)$ for the contents of the catalytic tape when it halts.]

Throughout this section, $s >= log n$, $c <= 2^(O(s))$, $s$ and $c$ are computable in space $O(s)$,
and $mM$ halts on every input and every initial catalytic tape. We also fix an input $x in {0,1}^n$. The objects defined below depend on $x$, but we leave it out of the notation.

#definition[
  A _configuration_ of $mM$ on inputs of length $n$ is a pair $sigma = chl gamma, v chr$, where $gamma in {0,1}^c$ is the contents of the catalytic tape and $v$ records the control state, the contents of the work tape, and the positions of the input, work, and catalytic heads.
]

The $v$ part has $O(1) + s + O(log n) + O(log s) + O(log c) = O(s)$ bits, using $s >= log n$ and $c <= 2^(O(s))$. So a machine with $O(s)$ work space can store the $v$ part of a configuration on its work tape.

#definition[
  A configuration is _halting_ if its control state is a halting state, and its _output_ is the bit $mM$ outputs in that state. For a non-halting configuration $sigma$, let $Gamma(sigma)$ be the configuration after one step of $mM$ on input $x$ from $sigma$. For halting $sigma$, $Gamma(sigma)$ is undefined.
]

For $tau in {0,1}^c$, the _start configuration_ $start(tau)$ has catalytic tape $tau$, the start state, a blank work tape, and all heads at position $0$. We encode $v$ so that $start(tau) = chl tau, 0 dots 0 chr$, so whether a configuration is a start configuration depends only on its $v$ part.

Since $mM$ halts on $x$ with initial catalytic tape $tau$, applying $Gamma$ repeatedly to $start(tau)$ eventually reaches a halting configuration, which we call $h_tau$. So $mM^tau (x)$ is the output of $h_tau$, and $C_mM (x, tau)$ is the catalytic tape of $h_tau$.

#definition[
  The _configuration graph_ $gG$ of $mM$ on $x$ has a node for every configuration, including those not reachable from any start configuration, and an edge from $sigma$ to $Gamma(sigma)$ for every non-halting $sigma$.

  Two configurations are in the same _component_ of $gG$ if they are connected by a path in $gG$ with edge directions ignored. For $tau in {0,1}^c$, let $gG_tau$ be the component of $gG$ containing $start(tau)$.
]

#lemma[
  For every $tau in {0,1}^c$, $gG_tau$ is a tree (when directions are ignored), $h_tau$ is the only halting configuration in $gG_tau$, and applying $Gamma$ repeatedly to any configuration in $gG_tau$ eventually reaches $h_tau$. In particular, if $start(tau') in gG_tau$ then $gG_(tau') = gG_tau$ and $h_(tau') = h_tau$.
] <tree>

#proof[
  Treat $gG_tau$ as a multigraph with directions ignored, with $V$ nodes, $ell$ of them halting. Any edge incident to a vertex in $gG_tau$ lies in $gG_tau$, and each non-halting node has exactly one outgoing edge while halting nodes have none, so $gG_tau$ has $V - ell$ edges. Since $gG_tau$ is connected, $V - ell >= V - 1$, so $ell <= 1$. Running $mM$ from $start(tau)$ reaches $h_tau$, so $h_tau in gG_tau$, so $ell = 1$. Hence $gG_tau$ is connected with $V - 1$ edges, so it is a tree.

  Let $sigma in gG_tau$. The sequence $sigma, Gamma(sigma), Gamma(Gamma(sigma)), dots$ stays in $gG_tau$. If no term of this sequence were halting, then by finiteness some configuration would appear twice, giving a cycle. Since $gG_tau$ is a tree, we must have that for some $k$, $Gamma^k (sigma)$ is a halting configuration in $gG_tau$, so $Gamma^k (sigma) = h_tau$.

  If $start(tau') in gG_tau$, then $gG_(tau') = gG_tau$, and $h_(tau')$ is a halting configuration in $gG_(tau')$, so $h_(tau') = h_tau$.]


#definition[
  Call $h_tau$ the root of $gG_tau$. For non-halting $sigma$, the _parent_ of $sigma$ is $Gamma(sigma)$. The _children_ of $sigma$ are the configurations $rho$ with $Gamma(rho) = sigma$. The _subtree_ of $sigma$ consists of the configurations from which applying $Gamma$ repeatedly reaches $sigma$, including $sigma$ itself.
]

One step of $mM$ changes only the state and the work and catalytic cells under the heads, and moves each head by at most one. So a child of $sigma$ differs from $sigma$ only in its state, its head positions, and the two cells under its work and catalytic heads. This leaves at most
$
  abs(Q) dot 3^3 dot 2^2 = O(1)
$
possible children. To list the children of $sigma$, we try each possibility $rho$ in a fixed order and keep those with $Gamma(rho) = sigma$. This orders the children, giving the _first_ and _last_ child of a configuration and the _next_ and _previous_ sibling of a non-halting one. Each check uses $O(s)$ work space, for the head positions of $rho$, and only _reads_ $gamma$.

#proposition[
*(Folklore).* There exist an ordering of the children of each configuration and deterministic catalytic subroutines using $O(s)$ work space that, given a configuration $sigma = chl gamma, v chr$ with
  $gamma$ on the catalytic tape and $v$ on the work tape, do the following:
  - $sans("Parent")^gamma (v)$: for non-halting $sigma$, change the configuration to $Gamma(sigma)$.
  - $sans("Rank")^gamma (v)$: for non-halting $sigma$, return the position of $sigma$ in the ordering of the children of $Gamma(sigma)$, leaving $gamma$ unchanged.
  - $sans("NumChildren")^gamma (v)$: return the number of children of $sigma$, leaving $gamma$ unchanged.
  - $sans("Child")^gamma (v, i)$: for $1 <= i <= sans("NumChildren")^gamma (v)$, change the configuration to the $i$-th child of $sigma$.
] <local>
#proof[
We follow the standard construction @Lan00 @CLMP25 @KMS26. First, the two "simulation" routines that actually move between configurations:
- $sans("Parent")$: run one step of $mM$ from $sigma$, changing the configuration to $Gamma(sigma)$.
- $sans("Child")$: try the possible children of $sigma$ in order, stop at the $i$-th $rho$ with $Gamma(rho) = sigma$, and change the configuration to $rho$.

Then the two "query" routines, which return a number on the work tape and leave the catalytic tape unchanged:
- $sans("NumChildren")$: count the possible children $rho$ with $Gamma(rho) = sigma$. This only _reads_ $gamma$.
- $sans("Rank")$: record how $sigma$ differs from $Gamma(sigma)$, then run $sans("Parent")$. Count the children of $Gamma(sigma)$ up to and including $sigma$, call this count $k$, run $sans("Child")$ with index $k$ to return to $sigma$, and return $k$.

Each routine stores $v$, at most two possible children, and an $O(1)$-bit counter, plus the $O(s)$
bits for each check, so each uses $O(s)$ work space.]


#definition[
  A _position_ is a pair $(sigma, a)$, where $sigma$ is a configuration and $a in {down, up}$.
]
Informally, $(chl gamma, v chr, down)$ means the walk is about to explore the subtree of $chl gamma, v chr$, and $(chl gamma, v chr, up)$ means it has finished that subtree and is heading back toward the root.

The machines $mM_->$ and $mM_<-$ take a position $(chl gamma, v chr, a)$ with $gamma$ on the catalytic tape and $v, a$ on the work tape.

#pseudo(name: $mM^gamma_->(v, a)$)[
  + *If* $a = down$:
    + $d <- sans("NumChildren")^gamma (v)$
    + *If* $d = 0$: *return* $(v, up)$ #comment[no children]
    + *Else:*
      + $v <- sans("Child")^gamma (v, 1)$ #comment[$chl gamma, v chr <-$ first child of $chl gamma, v chr$]
      + *Return* $(v, down)$
  + *If* $a = up$:
    + *If* $v$ is halting: *return* $(v, down)$ #comment[at the root]
    + *Else:*
      + $k <- sans("Rank")^gamma (v)$
      + $v <- sans("Parent")^gamma (v)$ #comment[$chl gamma, v chr <- Gamma (chl gamma, v chr)$]
      + $d <- sans("NumChildren")^gamma (v)$
      + *If* $k = d$: *return* $(v, up)$ #comment[came from the last child]
      + *Else:*
        + $v <- sans("Child")^gamma (v, k + 1)$ #comment[$chl gamma, v chr <-$ next sibling]
    + *Return* $(v, down)$
]

#pseudo(name: $mM^gamma_<-(v, a)$)[
  + *If* $a = up$:
    + $d <- sans("NumChildren")^gamma (v)$
    + *If* $d = 0$: *return* $(v, down)$ #comment[no children]
    + *Else:*
      + $v <- sans("Child")^gamma (v, d)$ #comment[$chl gamma, v chr <-$ last child of $chl gamma, v chr$]
      + *Return* $(v, up)$
  + *If* $a = down$:
    + *If* $v$ is halting: *return* $(v, up)$ #comment[at the root]
    + *Else:*
      + $k <- sans("Rank")^gamma (v)$
      + $v <- sans("Parent")^gamma (v)$ #comment[$chl gamma, v chr <- Gamma (chl gamma, v chr)$]
      + *If* $k = 1$: *return* $(v, down)$ #comment[came from the first child]
      + *Else:*
        + $v <- sans("Child")^gamma (v, k - 1)$ #comment[$chl gamma, v chr <-$ previous sibling]
    + *Return* $(v, up)$
]

The values $k$ and $d$ fit in $O(s)$ bits, so $mM^gamma_->$ and $mM^gamma_<-$ use $O(s)$ work space: they store only $v$, $a$, $k$, $d$, and the space used by the subroutines of @local.

For a position $p$, let $Pi(p)$ be the position $mM_->$ moves to from $p$, and $Pi inv (p)$ the position $mM_<-$ moves to.

#proposition[
  For every configuration $sigma$:
  - $Pi(sigma, down)$ is $(rho, down)$ if $sigma$ has a first child $rho$, and $(sigma, up)$ if $sigma$ has no children.
  - $Pi(sigma, up)$ is $(sigma, down)$ if $sigma$ is halting, $(rho, down)$ if $sigma$ has a next sibling $rho$, and $(Gamma(sigma), up)$ otherwise.
  - $Pi inv (sigma, up)$ is $(rho, up)$ if $sigma$ has a last child $rho$, and $(sigma, down)$ if $sigma$ has no children.
  - $Pi inv (sigma, down)$ is $(sigma, up)$ if $sigma$ is halting, $(Gamma(sigma), down)$ if $sigma$ is the first child of $Gamma(sigma)$, and $(rho, up)$ if $sigma$ has a previous sibling $rho$.
] <walk-rules>
#proof[
  Consider $Pi(sigma, up)$ with $sigma$ non-halting. By @local, $sans("Rank")$ sets $k$ so that $sigma$ is the $k$-th child of $Gamma(sigma)$, $sans("Parent")$ moves to $Gamma(sigma)$, and $sans("NumChildren")$ sets $d$ to the number of children of $Gamma(sigma)$. If $k = d$, then $sigma$ is the last child, and $mM^gamma_->$ returns $(Gamma(sigma), up)$. Otherwise, the next sibling of $sigma$ is the $(k+1)$-th child of $Gamma(sigma)$, and $mM^gamma_->$ moves there and returns $down$. The remaining cases are similar. In $mM^gamma_<-$, $k = 1$ means $sigma$ is the first child of $Gamma(sigma)$, and the $(k-1)$-th child is its previous sibling.
]

#lemma[
  For every position $p$, $Pi inv (Pi(p)) = p$ and $Pi(Pi inv (p)) = p$.
] <undo>
#proof[
  We first show $Pi inv (Pi(p)) = p$:
  - If $sigma$ has a first child $rho$, then $Pi(sigma, down) = (rho, down)$. Since $rho$ is not halting and is the first child of $Gamma(rho) = sigma$, we get $Pi inv (rho, down) = (sigma, down)$.
  - If $sigma$ has no children, then $Pi(sigma, down) = (sigma, up)$, and $Pi inv (sigma, up) = (sigma, down)$.
  - If $sigma$ is halting, then $Pi(sigma, up) = (sigma, down)$, and $Pi inv (sigma, down) = (sigma, up)$.
  - If $sigma$ has a next sibling $rho$, then $Pi(sigma, up) = (rho, down)$. Since $rho$ is not halting and its previous sibling is $sigma$, we get $Pi inv (rho, down) = (sigma, up)$.
  - Otherwise, $sigma$ is the last child of $Gamma(sigma)$, so $Pi(sigma, up) = (Gamma(sigma), up)$ and $Pi inv (Gamma(sigma), up) = (sigma, up)$.

  So $Pi$ is injective. There are finitely many positions, so $Pi$ is a bijection. Given $p$, write $p = Pi(q)$. Then $Pi(Pi inv (p)) = Pi(Pi inv (Pi(q))) = Pi(q) = p$.]

#lemma[
  Let $sigma in gG_tau$. Starting at $(sigma, down)$ and applying $Pi$ until first reaching $(sigma, up)$, the walk visits $(rho, down)$ and $(rho, up)$ exactly once for every $rho$ in the subtree of $sigma$, and visits no other positions.
] <subtree>
#proof[
  We induct on the number of configurations in the subtree of $sigma$.

  If $sigma$ has no children, its subtree is just $sigma$, and $Pi(sigma, down) = (sigma, up)$ by @walk-rules. So the walk visits $(sigma, down)$, $(sigma, up)$ and nothing else.

  Otherwise, let $rho_1, dots, rho_d$ be the children of $sigma$ in order. The subtree of $sigma$ is $sigma$ together with the subtrees of $rho_1, dots, rho_d$. These subtrees do not overlap, since applying $Gamma$ repeatedly from a configuration follows a single path, and none of them contains $sigma$. Each subtree is smaller than the subtree of $sigma$, so the claim holds for each $rho_i$.

  By @walk-rules, $Pi(sigma, down) = (rho_1, down)$. By the claim for $rho_1$, the walk then visits each position of the subtree of $rho_1$ once and reaches $(rho_1, up)$. Since $rho_1$ is not halting, @walk-rules sends $(rho_1, up)$ to $(rho_2, down)$ if $d > 1$, and to $(sigma, up)$ if $d = 1$. Repeating this, the walk goes through the subtrees of $rho_1, dots, rho_d$ in order, then reaches $(sigma, up)$.

  So the walk visits $(sigma, down)$, then each position of each subtree of a child once, then $(sigma, up)$. It does not reach $(sigma, up)$ earlier, since $sigma$ is in none of the child subtrees.
]

The _tour_ of $gG_tau$ is the list of positions visited by starting at $(h_tau, down)$ and applying $Pi$ until first reaching $(h_tau, up)$.

#corollary[
  The tour of $gG_tau$ contains every position $(sigma, down)$ and $(sigma, up)$ with $sigma in gG_tau$ exactly once, and ends at $(h_tau, up)$. So, starting from any such position and applying $Pi$ repeatedly moves along the rest of the tour and reaches $(h_tau, up)$, and every position passed on the way has its configuration in $gG_tau$.
] <tour>

#proof[
  By @tree, every configuration in $gG_tau$ reaches $h_tau$ by applying $Gamma$ repeatedly. Every configuration that reaches $h_tau$ is connected to it, so it is in $gG_tau$. So the subtree of $h_tau$ is exactly $gG_tau$, and by @subtree with $sigma = h_tau$, the tour visits $(sigma, down)$ and $(sigma, up)$ exactly once for every $sigma in gG_tau$. Furthermore, the tour visits no other positions, and ends at $(h_tau, up)$.

  By the above, every position with configuration in $gG_tau$ is on the tour. Applying $Pi$ to a position on the tour gives the next position on the tour, so applying $Pi$ repeatedly follows the rest of the tour to $(h_tau, up)$, passing only positions with configuration in $gG_tau$.]

#definition[
  Let $B = {tau in {0,1}^c : C_mM (x, tau) != tau}$. Call $tau$ _first_ if, starting at $(start(tau), up)$ and applying $Pi$, the walk reaches $(h_tau, up)$ before any $(start(tau'), up)$ with $tau' != tau$. Let $F$ be the set of first tapes.
]

We say $tau'$ is a _tape of_ $gG_tau$ if $start(tau') in gG_tau$.

#lemma[
  For every $tau in {0,1}^c$:
  #set enum(numbering: "(a)")
  + exactly one tape of $gG_tau$ is in $F$, and
  + at most one tape of $gG_tau$ is not in $B$.

  Consequently, $2^c - abs(F) <= abs(B)$.
] <first>
#proof[
  \
  #h(3em) _To do_
]

HI
