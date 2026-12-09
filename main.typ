#import "preamble.typ": *
#show: init.with(title: "Probably Catalytic Computation")

= Probably-Catalytic Computation
\

#block(inset: 10pt, stroke: 0.5pt)[
  *Working draft* (updated #datetime.today().display()). BS thesis, University of
  Chicago, advised by János Simon. These sections are written separately and
  not yet unified; notation may vary between them. The main result is in.
]


#include "content/reversibility.typ"
#include "content/zpcat.typ"
#include "content/pcl.typ"

=== Reading List / Bibliography
#bibliography("refs.bib", style: "alpha.csl", full: true, title: none)
