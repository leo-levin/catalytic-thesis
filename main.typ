#import "preamble.typ": *
#show: init.with(title: "")

= Probably-Catalytic Computation
\

#block(inset: 10pt, stroke: 0.5pt)[
  *Working draft* (updated #datetime.today().display()). Sections are largely written separately and not yet unified. Also, notation hasn't been solidifed.
]


#outline(indent: 0pt, target: heading.where(level: 2))

#pagebreak()

#include "content/pcl.typ"

#pagebreak()

#include "content/reversibility.typ"

#pagebreak()

#include "content/zpcat.typ"

#pagebreak()

== Reading List / Bibliography
#bibliography("refs.bib", style: "alpha.csl", full: true, title: none)
