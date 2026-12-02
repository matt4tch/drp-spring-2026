#import "@preview/touying:0.7.4": *
#import "../../styles/slides.typ": thm

= Proof of Theorem 1

== Reducing $L g=g$ to derivative convergence

#[
  #set text(size: 21pt)
  We have
  $
    g & =lim_(n->oo) L (L^n f)                                        && "(by definition of" g")" \
      & =lim_(n->oo) sum_(j=0)^m a_j dot (L^n f)^((j)) quad           && ("applying" L "to" L^n f) \
      & limits(=)^?sum_(j=0)^m a_j dot lim_(n->oo) (L^n f)^((j)) quad && "(by linearity of limits)" \
      & limits(=)^? sum_(j=0)^m a_j dot g^((j))                       && ("by" suit.spade) \
      & =L g                                                          && ("by definition of" L)
  $
  *What remains to prove.* $(L^n f)^((j)) -> g^((j))$ pointwise for all $0<=j<=m quad (suit.spade)$
]

// Presenter prompt: keep this as a roadmap; add a backup slide for a claim if needed.

== A criterion for derivative convergence

For a compact interval $K subset.eq RR$, define $norm(f)_K := sup_(x in K) abs(f(x))$.

#thm(variant: [Lemma 2 · Local derivative convergence])[
  Let $(v_n)_(n>=0)$ be a sequence in $C^oo (RR)$ converging pointwise to $g$.
  Suppose that for every compact interval $K subset.eq RR$ and every $j >=0$,
  $
    sup_(n>=0) norm(v_n^((j)))_K < oo.
  $
  Then
  #enum[
    $g in C^oo (RR)$.
  ][
    $v_n^((j)) -> g^((j))$ locally uniformly for every $j>=0$.
  ]
]

== Applying Lemma 2 to the iterates

Take $v_n=L^n f$. By assumption, $v_n -> g$ pointwise.
If the bound $(suit.club)$ below holds, then
$
      & v_n^((j)) -> g^((j)) "locally uniformly for all" j>=0 && "(by Lemma 2)" \
  ==> & v_n^((j)) -> g^((j)) "pointwise for all" 0<=j<=m      &&
$
which proves $(suit.spade)$.

*What remains to prove.* For every compact interval $K ⊆ RR$ and every $j>=0$,
$
  sup_(n>=0) norm((L^n f)^((j)))_K < oo. quad (suit.club)
$

== Uniform derivative bounds for the iterates

#text(size: 18.5pt)[
  #thm(variant: [Lemma 3 · Local derivative estimates])[
    Let $L$ have positive order and real-analytic coefficients and let $f$ be
    real analytic. Suppose $sup_(n>=0) abs((L^n f) (x))<oo$
    for every $x in RR$. Then for each compact interval $K ⊆ RR$, there exist
    $C,r>0$ such that
    $
      norm((L^n f)^((q)))_K<=C q! r^(-q) quad (forall n,q >=0).
    $
  ]
]
#text(size: 18.818692001pt)[
  Since $L^n f -> g$ pointwise, the iterates are pointwise bounded.
  Fix a compact interval $K ⊆ RR$ and a derivative order $j$. By Lemma 3, we have that for all $n>=0$,
  $
                   norm((L^n f)^((j)))_K & <= C j! r^(-j) \
    ==> sup_(n>=0) norm((L^n f)^((j)))_K & <= C j! r^(-j) < oo
  $
  which proves $(suit.club)$.
]

== Taylor polynomial and remainder

#[
  #set text(size: 21pt)
  Fix $x_0 in RR$ and $K=[x_0-s,x_0+s]$, where $s>0$.

  For $N>=0$, define
  $
    display(T_N (x):=sum_(q=0)^N frac(g^((q)) (x_0), q!)(x-x_0)^q).
  $

  #thm(variant: [Taylor's Theorem])[
    If $g$ is $C^(N+1)$ and there is $M>0$ such that $abs(g^((N+1))(x))<=M$ for all $x in K$, then
    $
      abs(g(x)-T_N (x)) <= frac(M, (N+1)!) abs(x-x_0)^(N+1) quad (forall x in K).
    $
  ]
]

== Derivative bounds for the limit

#[
  #set text(size: 21pt)
  Choose $C,r>0$ from Lemma 3 for this $K$. For each $q >= 0$,
  $
        & g^((q)) =lim_(n->oo) (L^n f)^((q)) quad "uniformly on" K   && "(by Lemma 2)" \
    ==> & norm(g^((q)))_K =lim_(n->oo) norm((L^n f)^((q)))_K         && "(by continuity of the sup seminorm)" \
        & norm(g^((q)))_K <=C q! r^(-q) quad "("suit.heart.filled")" && "(by Lemma 3)"
  $

  The derivative bound ($suit.heart$) with $q=N+1$ gives, for all $x in K$,
  $
    abs(g^((N+1))(x))<= norm(g^((N+1)))_K <= C (N+1)! r^(-(N+1))=:M.
  $
]

== The limit equals its Taylor series locally

For every $x$ with $abs(x-x_0)<min{s,r}$,
$
  abs(g(x)-T_N (x)) & <= frac(M, (N+1)!) abs(x-x_0)^(N+1)                       && "(Taylor remainder bound)" \
                    & = frac(C (N+1)! r^(-(N+1)), (N+1)!) abs(x-x_0)^(N+1) quad && \
                    & = C lr((frac(abs(x-x_0), r)))^(N+1).
$

Since $abs(x-x_0)/r<1$, the bound tends to zero as $N -> oo$.
Thus $T_N (x) -> g(x)$ near every $x_0 in RR$, so $g$ is real analytic.
