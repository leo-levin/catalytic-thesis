#import "preamble.typ": *
#show: init.with(title: "")
#set heading(numbering: "1.1")

#text(size: 1.6em, weight: "bold")[Probably-Catalytic Computation]
\

#block(inset: 10pt, stroke: 0.5pt + fg)[
  *Working draft* (updated #datetime.today().display()). Sections are largely written separately and not yet unified. Also, notation hasn't been solidifed.
]


#outline(indent: 0pt, target: heading.where(level: 1))


#pagebreak()

#block(fill: if dark { rgb("#1f3350") } else { blue.lighten(80%) }, stroke: 0.5pt + blue, inset: 8pt, width: 100%)[*Note:* The main result here is largely superseded by @sec:zpcat, but it is solid writing and will likely end up in introduction. This was written for WRIT13300 Little Red Schoolhouse as a standalone piece of writing.]
#v(-2em)
#include "content/pcl.typ"

#pagebreak()

#include "content/reversibility.typ"

#pagebreak()

#include "content/zpcat.typ"

#pagebreak()

#heading(numbering: none)[Bibliography / Reading List]
#bibliography("refs.bib", style: "alpha.csl", full: true, title: none)
