#import "@preview/touying:0.7.4": *
#import "../../styles/slides.typ": thm

= Proof of Theorem 1

== Uniform derivative bounds for the iterates

For a compact interval $K subset.eq RR$, define $norm(f)_K := sup_(x in K) abs(f(x))$.

#thm(variant: [Proposition 2 · Local derivative estimates])[
  Let $m >=1$ and let $L=sum_(j=0)^m a_j D^j$ have order $m$.
  Suppose $f,a_0,dots,a_m$ are real analytic on $RR$, and $sup_(n>=0) abs((L^n f)(x))<oo$ for every $x in RR$.
  For each compact interval $K ⊆ RR$, there exist $C,r>0$ such that
  $
    norm((L^n f)^((q)))_K<=C q! r^(-q) quad (n,q >=0).
  $
]

// Presenter prompt: keep this as a roadmap; add a backup slide for a claim if needed.

== The derivatives converge locally uniformly

#thm(variant: [Lemma 3 · Pointwise convergence and local derivative bounds])[
  Suppose $v_n in C^oo (RR)$ converge pointwise to $g$.
  If $sup_(n>=0) norm(v_n^((j)))_K<oo$ for each compact interval
  $K ⊆ RR$ and each $j>=0$, then $g in C^oo (RR)$ and
  $v_n^((j)) -> g^((j))$ locally uniformly for every $j>=0$.
]

Take $v_n=L^n f$. Theorem 1 assumes pointwise convergence, and
Proposition 2 supplies the derivative bounds.

== The limit satisfies $L g=g$

#[
  #set text(size: 21pt)
  Fix $x in RR$. By Lemma 3, for each $0<=j<=m$, $(L^n f)^((j)) (x) -> g^((j)) (x) quad (suit.spade)$.
  $
    g(x) & =lim_(n->oo) (L^(n+1)f)(x)                              && "(by pointwise convergence)" \
         & =lim_(n->oo) sum_(j=0)^m a_j (x)(L^n f)^((j)) (x) quad  && ("applying" L "to" L^n f) \
         & =sum_(j=0)^m a_j (x) lim_(n->oo) (L^n f)^((j)) (x) quad && "(by linearity of limits)" \
         & =sum_(j=0)^m a_j (x)g^((j)) (x)                         && ("by" (suit.spade)) \
         & =(L g)(x)                                               && ("by definition of" L)
  $

  Since $x$ was arbitrary, $L g=g$.
]

== Derivative bounds for the limit

Fix $x_0 in RR$ and $K=[x_0-s,x_0+s]$, where $s>0$.
For each $q >= 0$,
$
      & g^((q)) =lim_(n->oo) (L^n f)^((q)) quad "uniformly on" K   && "(by Lemma 3)" \
  ==> & norm(g^((q)))_K =lim_(n->oo) norm((L^n f)^((q)))_K         && "(by continuity of the sup seminorm)" \
      & norm(g^((q)))_K <=C q! r^(-q) quad "("suit.heart.filled")" && "(by Proposition 2, for some" C,r>0")"
$

== Taylor polynomial and derivative bound

For each $N>=0$, define
$
  T_N (x)=sum_(q=0)^N frac(g^((q)) (x_0), q!)(x-x_0)^q.
$

The derivative bound ($suit.heart$) with $q=N+1$ gives, for all $x in K$
$
  abs(g^((N+1))(x))<= norm(g^((N+1)))_K <= C (N+1)! r^(-(N+1))=:M
$

== The limit equals its Taylor series locally

For every $x$ with $abs(x-x_0)<min{s,r}$,
$
  abs(g(x)-T_N (x)) & <= frac(M, (N+1)!) abs(x-x_0)^(N+1)                       && "(Taylor remainder bound)" \
                    & = frac(C (N+1)! r^(-(N+1)), (N+1)!) abs(x-x_0)^(N+1) quad && \
                    & = C lr((frac(abs(x-x_0), r)))^(N+1).
$

Since $abs(x-x_0)/r<1$, the bound tends to zero as $N -> oo$.
Thus $T_N (x) -> g(x)$ near every $x_0 in RR$, so $g$ is real analytic.
