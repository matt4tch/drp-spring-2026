#import "@preview/touying:0.7.4": *
#import "../../styles/slides.typ": thm

= Generalizing the first-order result

== Two natural generalizations

What happens when
#enum[
  the leading coefficient is somewhere zero?
][
  the order of the operator exceeds one?
]

== When the leading coefficient vanishes

For $h in C^oo (RR)$, define
$
  (L_2 h)(x):=-frac(x^3, 2)h'(x)+(1-x^2)h(x) quad (x in RR).
$
Take the smooth input $f(0)=1$, $f(x)=1-e^(-1/x^2)$ for $x!=0$.
Its iterates satisfy
$
  (L_2^n f)(x) -> cases(1 & "if" x=0, 0 & "if" x!=0).
$
Thus, when the leading coefficient is allowed to vanish, the limit need not be continuous (let alone smooth).

== When the order exceeds one

Define $L_3 h:=D^3 h$ for $h in C^oo (RR)$.
Its leading coefficient is identically $1$, so it is nowhere zero.

// The proposed construction equals zero near -1 and exp(x)-1 near 1.
// Continue those same formulas on the two exterior half-lines.
*Claim.* There exists $f in C^oo (RR)$ such that $L_3^n f -> g$ pointwise yet $g in.not C^1 (RR)$.

== Strengthening the assumptions

#thm(variant: [Theorem 3.3 · Analytic fixed-point limits])[
  Let $m >=1$ and define
  $
    L=sum_(j=0)^m a_j D^j
  $
  where $a_0,dots,a_m$ are real analytic on $RR$ and $a_m$ is not
  identically zero. If $f:RR->RR$ is real analytic and $L^n f$
  converges pointwise to $g$, then
  + $L g=g$.
  + $g$ is real analytic.
]
