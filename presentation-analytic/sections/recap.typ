#import "@preview/touying:0.7.4": *

= Recap of last time

== The question we started with

#grid(
  columns: (1fr, 1fr),
  column-gutter: 18pt,
  align: center + horizon,
  stack(
    spacing: 3pt,
    link("https://mathoverflow.net/q/413165", image(
      "../../presentation/assets/mathoverflow/paul-cusson-badge.png",
      height: 31pt,
      alt: "Paul Cusson’s MathOverflow question",
    )),
    image(
      "../../presentation/assets/mathoverflow/question-crop-left-tight.png",
      width: 100%,
      alt: "Paul Cusson’s question on limits of successive derivatives.",
    ),
  ),
  stack(
    spacing: 3pt,
    link("https://mathoverflow.net/a/413247", image(
      "../../presentation/assets/mathoverflow/terence-tao-badge.png",
      height: 31pt,
      alt: "Terence Tao’s MathOverflow answer",
    )),
    image(
      "../../presentation/assets/mathoverflow/tao-theorem.png",
      width: 100%,
      alt: "The analyticity theorem from Terence Tao’s answer.",
    ),
  ),
)

For $f in C^oo (RR)$, define $D := dif / (dif x)$. If $D^n f -> g$ pointwise, must $g$ be smooth and satisfy $D g=g$?

== What the previous DRP established

For $L=a D+b$ and smooth $f,a,b$ with $a$ nowhere zero,
$
  L^n f -> g "pointwise" quad ==> quad g in C^oo (RR), quad L g=g.
$
Also, for $k in {1,2}$ and smooth $f$,
$
  (x^k D)^n f -> g "pointwise" quad ==> quad g in C^oo (RR), quad (x^k D) g=g.
$
