#import "@preview/touying:0.7.4": *
#import "../../styles/paper.typ": thm

= Generalizing the first-order result

== Two natural generalizations

What happens when
#enum[
  the leading coefficient is somewhere zero?
][
  the order of the operator exceeds one?
]

== When the leading coefficient vanishes

For $f in C^oo (RR)$, define
$
  (L_1 f)(x):=-frac(x^3, 2)f'(x)+(1-x^2)f(x) quad (x in RR).
$
Take the smooth input $h(0)=1$, $h(x)=1-e^(-1/x^2)$ for $x!=0$.
Its iterates satisfy
$
  (L_1^n h)(x) -> cases(1 & "if" x=0, 0 & "if" x!=0).
$
Thus, when the leading coefficient is allowed to vanish, the limit need not be continuous (let alone smooth).

== When the order exceeds one

Define $L_2:=D^3$. Its leading coefficient is identically $1$, so it is nowhere zero. There exists an $h in C^oo (RR)$ such that $L_2^n h$ converges to a discontinuous limit.

== Strengthening the assumptions

#thm(variant: [Theorem 1 · Analytic fixed-point limits], numbering: none)[
  Let $L$ be a linear differential operator of positive order $m$, given by
  $
    L=sum_(j=0)^m a_j D^j
  $
  where $a_0,dots,a_m$ are real analytic on $RR$. If $f:RR->RR$ is real analytic and $L^n f$
  converges pointwise to $g$, then
  + $L g=g$.
  + $g$ is real analytic.
]
