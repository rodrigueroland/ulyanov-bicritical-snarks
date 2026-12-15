// Standalone paper. Build with Typst 0.15.1. No imports or external fonts.
#let byline = "Rodrigue ROLAND"
#let orcid = "https://orcid.org/0009-0007-1319-7083"
#let edition = "1.4"
#let title = "Counterexamples to Ulyanov’s conjecture on bicritical snarks"
#set document(
  title: title, author: byline, date: datetime(year: 2026, month: 12, day: 15),
  description: "Version " + edition + ". Preprint with Lean certificates.",
  keywords: ("bicritical snark", "group connectivity", "prescribed boundary", "Blanuša snark", orcid),
)
#set page(
  paper: "a4", margin: (x: 28mm, top: 26mm, bottom: 24mm),
  header-ascent: 42%,
  header: context {
    let n = counter(page).get().first()
    if n > 1 {
      set text(size: 9pt)
      grid(columns: (19pt, 1fr, 19pt), align: (left, center, right),
        if calc.even(n) {str(n)},
        smallcaps[Almost group connectivity of bicritical snarks],
        if calc.odd(n) {str(n)})
    }
  },
  footer: context if counter(page).get().first() == 1 {
    set text(size: 9pt)
    align(center)[1]
  },
)
#set text(font: "New Computer Modern", size: 11pt, lang: "en", region: "GB")
#show math.equation: set text(font: "New Computer Modern Math")
#set par(justify: true, leading: .58em, first-line-indent: 1.35em, spacing: .61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(width: 100%,
  above: if it.numbering == none {.8em} else {1.24em},
  below: if it.numbering == none {.63em} else {.91em})[
  #align(center)[#text(size: 11pt, weight: "regular")[
    #if it.numbering != none {counter(heading).display() + h(.38em)}#smallcaps(it.body)
  ]]
]
#show math.equation.where(block: true): set block(above: .88em, below: .88em)
#let thm(label, body) = block(above: 1.08em, below: .8em)[*#label.* #emph(body)]
#let proof = [#emph[Proof.]#h(.3em)]
#let qed = [#h(.35em)#h(1fr)#box[$square.stroked$]]
#let K = $ZZ_2^2$
#let C = $ZZ_4$
#let rule = .5pt + black
#let refline(i, body) = block(above: 3.45pt, below: 3.45pt)[
  #grid(columns: (15pt, 1fr), [\[#i\]], body)
]

// Both panels use the same order on the two cycles as the Lean certificate.
#let drawing() = {
  let seg(a,b,w: .62pt) = place(top+left,line(
    start:(a.at(0)*1pt, a.at(1)*1pt), end:(b.at(0)*1pt,b.at(1)*1pt),stroke:w))
  let label(x,y,t) = place(top+left,dx:(x - 11)*1pt,dy:(y - 7)*1pt,
    box(width:22pt,height:14pt)[#align(center+horizon,t)])
  let dot(x,y,t) = {
    place(top+left,dx:(x - 6)*1pt,dy:(y - 6)*1pt,
      circle(radius:6pt, stroke:.56pt, fill:white))
    label(x,y,t)
  }
  let arrow(x,y,dir:1) = {
    for s in (-1,1) {seg((x - dir*4,y+s*1.7),(x,y))}
  }
  let path(..pts) = {
    let a=pts.pos()
    for i in range(1,a.len()) {seg(a.at(i - 1),a.at(i))}
  }
  set text(size: 9pt)
  box(width:402pt, height:102pt, {
    let xx = (29,61,93,125)
    let yy = (24,78)
    let mate(a,b) = place(top+left,line(
      start:(a.at(0)*1pt,a.at(1)*1pt),end:(b.at(0)*1pt,b.at(1)*1pt),
      stroke:(paint:black,thickness:.56pt,dash:(array:(2.6pt,1.9pt)))))
    for (i,j) in ((0,2),(1,0),(2,3),(3,1)) {mate((xx.at(i),24),(xx.at(j),78))}
    for (row,ids,l,r) in ((0,(4,3,8,5),$x$,$x'$),(1,(2,7,9,6),$y$,$y'$)) {
      let y = yy.at(row)
      seg((9,y),(147,y))
      for x in (20,47,79,111,144) {arrow(x,y)}
      for (i,id) in ids.enumerate() {dot(xx.at(i),y,str(id))}
      label(3,y,l)
      label(155,y,r)
    }
    for (x,id) in ((224,$B_1$),(282,$B_2$),(354,$B_k$)) {
      place(top+left,dx:x*1pt,dy:24pt,rect(width:30pt,height:54pt,stroke:.62pt))
      label(x+15,51,id)
    }
    for y in (35,67) {
      for (a,b) in ((193,224),(254,282),(312,324),(342,354),(384,400)) {
        seg((a,y),(b,y))
      }
      label(333,y,[$dots.c$])
      for x in (213,271,350,396) {arrow(x,y)}
    }
    path((400,35),(400,8),(193,8),(193,35))
    path((400,67),(400,94),(193,94),(193,67))
    arrow(296,8,dir:-1)
    arrow(296,94,dir:-1)
    mate((193,35),(193,67))
    dot(193,35,$U$)
    dot(193,67,$V$)
    label(208,26,$X$)
    label(208,58,$Y$)
  })
}

#align(center)[
  #text(size: 18.5pt, weight: "semibold")[
    Counterexamples to Ulyanov’s conjecture\
    on bicritical snarks
  ]
  #v(.52em)
  #text(size: 12pt, byline)
  #v(.23em)
  #text(size: 9.5pt, link(orcid, orcid))
]
#v(.38em)
#pad(x: 1.65em)[
  #set text(size: 10pt)
  #set par(leading: .51em)
  #smallcaps[Abstract.] For each abelian group of order four, Ulyanov asked whether
  nonzero edge labels on a bicritical snark can realise every zero-sum
  vertex demand except the identically zero demand. A single
  hypohamiltonian snark on 66 vertices gives a negative answer for each
  group. The two impossible demands have the same support of size 16.
  On type 1 generalised Blanuša snarks the fraction of zero-sum demands
  that can be realised tends to zero as the order increases.
]
= The question and the graph

Let $A$ be #K or #C and put $A^ast = A without {0}$. On an oriented graph $G$,
a boundary #box[$b: V(G) arrow.r A$] is _balanced_ if its values sum to zero. It is
_admissible_ if there is a labelling #box[$f: E(G) arrow.r A^ast$] such that
$ b(v) = sum_(e " entering " v) f(e) - sum_(e " leaving " v) f(e)
    quad "for each" v in V(G). $
Reversing one edge and negating its label leaves $b$ unchanged. Negating all
labels recovers the sign convention of~\[1\].

Group connectivity~\[3\] requires every balanced boundary to be admissible.
For _almost $A$-connectivity_ we exempt the zero boundary. A _snark_ is a
cyclically 4-edge-connected cubic graph of girth at least five with no proper
3-edge-colouring. It is _bicritical_ if every deletion of two distinct vertices
leaves a 3-edge-colourable graph. Ulyanov~\[1, Problem~7.1\] asked whether all
bicritical snarks are almost $A$-connected for both groups. He checked the
Petersen graph and the two Blanuša snarks of order 18. Report~\[5\] records
positive tests on the 278 bicritical snarks listed up to order 32.

For $k>=1$, form two disjoint cycles $X,Y$ of length $4k+1$. Use $k$ disjoint copies of the rows $4385$ and $2796$. In copy order, $X$ runs from $U$ through the top rows and back to $U$, and $Y$ from $V$ through the bottom rows and back to $V$. Add $U V$ and
the four matching edges $49,32,86,57$ in each copy. This gives Watkins’
type 1 generalised Blanuša snark $G_k$ of order $8k+2$~\[2, §2\].
Deleting two adjacent vertices from the Petersen graph gives $B$, the dipole $"Id"_8$ in~\[4, §§4, 7\].

#v(.22em)
#align(center, drawing())
#align(center)[#text(size:9.55pt)[
  #smallcaps[Figure 1.] A copy of $B$ and the graph $G_k$. The two rows follow
  $4385$ and $2796$.\
  Dashed edges form the matching. Crossings are not vertices.
]]
#thm[Theorem 1][For $k>=8$, the graph $G_k$ is a hypohamiltonian bicritical
snark. For each of #K and #C it has an inadmissible balanced boundary
supported precisely on vertices 2 and 6 of the first eight copies of $B$.]

#v(1fr)
#block(width:100%)[#text(size:8.6pt)[15 December 2026 #h(1fr) Preprint #h(1fr) Version #edition]]
#pagebreak()

= The two cycles and the Petersen fragment

Orient $X,Y$ as in Figure~1 and $U V$ from $U$ to $V$. At a copy of $B$ write
$(x,y)$ for the labels entering at $4,2$ and $(x',y')$ for those leaving at $5,6$.

#thm[Lemma 2][If all edge labels, including those on the four incident edges,
are nonzero and the boundary vanishes on $B$, then $(x',y')=(x,y)$.]

#proof We first show that $G_1$, the Petersen graph, admits no nowhere-zero
flow over either group. In a cubic graph without semiedges, a zero boundary
over #K means the three nonzero labels at each vertex are distinct.
Over #C, each vertex has exactly two odd labels by parity, since three
copies of 2 cannot sum to zero. On any cycle of odd-labelled edges, the
edges leaving its vertex set all carry 2. Summing the boundary shows that
the cut has even size. By cubicity the cycle has even length. Alternating
two colours on each such cycle leaves a matching for the third colour.

Yet $G_1$ has no 3-edge-colouring. Write $U=0,V=1$. The pentagons
$01234$ and $57968$ are joined by spokes from $i$ to $i+5$, $0<=i<=4$.
A perfect matching uses an odd number of spokes. Three would leave
two indices adjacent on both pentagons, impossible since the steps are
$±1$ and $±2$ modulo five. Five leave the pentagons as complement.
With just one, rotate it to $05$. The complement consists of $01694$
and $23857$. A colour class would instead leave only even cycles.

Now $x+y=x'+y'$ by summation on $B$. If $x'!=x$, restore $U,V$ and
label $U V$ by $x'-x=y-y'$. Both new vertices balance, producing the
forbidden flow on $G_1$. Thus $x'=x$ and $y'=y$. #qed

#thm[Proposition 3][For every $k>=1$, $G_k$ is a hypohamiltonian bicritical snark.]

#proof A 3-edge-colouring gives a zero boundary over #K. Lemma~2 would
then force label zero on $U V$. This also rules out a Hamilton cycle,
since alternating two colours on it would leave a matching.

A cycle of length below five would need two matching edges joining
consecutive vertices on both cycles. In $X$-order $4385$, the partners on $Y$
are $9267$. No successive partners are adjacent, even at joins or at $U$.

A cut of size at most three cannot split both cycles, as each split takes
two edges. If it splits one, at most one matching edge crosses. Thus at most
one vertex lies opposite the intact cycle. Separating the two intact cycles
would cut all $4k+1$ matching edges.

The spanning paths $43279685$ and $23497586$ traverse an intact copy
from 4 to 5 and from 2 to 6, respectively. After deleting $U$, use the latter
throughout and close at $V$. After deleting $V$, use the former and close at $U$.
For deletions within a copy use the table.
#align(center)[
  #set text(size:10pt)
  #table(columns: (auto,auto,auto,auto,auto), align: center, stroke:none,
    inset:(x:9pt,y:4pt), table.hline(stroke:rule),
    [Deleted vertex], [2], [4], [5], [6],
    [Path], [$4385796$], [$2386975$], [$4972386$], [$2794385$],
    table.hline(stroke:.32pt),
    [Deleted vertex], [7], [9], [3], [8],
    [Path(s)], [$2349685$], [$4327586$], [$4972$ and $586$], [$432$ and $5796$],
    table.hline(stroke:rule))
]

A single path switches rows. Extend its ends by the corresponding
spanning paths and close through $U V$. In the last two cases the paths
pair the inputs and the outputs. Using $4385$ and $2796$ elsewhere and
omitting $U V$ gives one cycle. This proves hypohamiltonicity.

A second deletion leaves a spanning path. Its ends have lost an incident
edge, so the edges off the path form a matching. Give them one colour
and alternate the other two on the path. #qed

#pagebreak()
#show math.equation.where(block: true): set block(above: .58em, below: .58em)
= Excluding every initial sum

Write $Y(p,q)$ for the boundary with values $p,q$ at vertices 2 and 6
and zero elsewhere in $B$. The sum $s=x+y$ changes to $s'=x'+y'=s-p-q$.

#thm[Lemma 4][Let $p,t,u$ be the three distinct elements of $A^ast$.
With every edge label nonzero, two consecutive copies carrying $Y(p,-t)$
and $Y(t,-u)$ cannot have incoming sum $p$.]

#proof Suppose the first sum is $p$. The next two are $t,u$. At these three
cuts write $(x_i,y_i)$ for the labels and $s_i$ for their sum, $i=0,1,2$.
Replace each $y_i$ by $y_i-s_i=-x_i$. The new labels are nonzero.
The changes cancel the prescribed values in both copies, since the middle
edge leaves one copy and enters the next. Lemma~2 yields $x_0=x_1=x_2$.
Originally each $y_i$ was nonzero, so this common label avoids $p,t,u$.
No nonzero element remains. #qed

#emph[Proof of Theorem 1.] Use $0,1,2,3$ with bitwise XOR in #K and addition
modulo four in #C. Write $Y_(p q)=Y(p,q)$. Use the table on the first eight
copies and set all other values to zero.
#align(center)[
  #table(columns:(auto, auto, auto, auto, auto), align:center, stroke:none,
    inset:(x:10pt,y:4pt), table.hline(stroke:rule),
    [Group], [Pair 1], [Pair 2], [Pair 3], [Pair 4],
    table.hline(stroke:.32pt),
    [#K], [$Y_21 thin Y_13$], [$Y_23 thin Y_31$], [$Y_21 thin Y_13$], [$Y_23 thin Y_31$],
    [#C], [$Y_21 thin Y_33$], [$Y_21 thin Y_33$], [$Y_21 thin Y_33$], [$Y_21 thin Y_33$],
    table.hline(stroke:rule))
]
Every pair excludes the sum 2 by Lemma~4. Take $(p,t,u)=(2,1,3)$ or
$(2,3,1)$ in #K and $(2,3,1)$ in #C. The four totals $p-u$ are $1,3,1,3$
and $1,1,1,1$, respectively. Both lists have partial sums $0,1,2,3,0$.
The last zero gives balance. For initial sum $theta$ the pairs receive
#box[$theta,theta-1,theta-2,theta-3$]. One of these is 2. For related arguments on
the 4-cycle see~\[6, 7\]. #qed

#thm[Corollary 5][For a uniformly random balanced boundary on $G_k$ and
either group, the probability of admissibility tends to zero. In fact,
$ Pr(b " is admissible") <= 4 (1 - 3 dot 4^(-16))^m, quad m = floor(k/3). $]

#proof The chain entries are independent and uniform since every assignment
has four balanced completions at $U,V$. Fix an initial sum and subtract
successive copy totals. In each disjoint triple the first copy makes the next
sum uniform given the past. The last two copies are independent of this
sum. Lemma~4 gives six patterns by permuting $p,t,u$ and six more by
using vertices 4 and 5 in place of 2 and 6. These twelve disjoint patterns
each have probability $4^(-16)$ and exclude one sum out of four. Thus the
conditional probability of exclusion is at least #box[$3 dot 4^(-16)$].
Multiply the survival bounds and sum over the four starts. #qed

#block(above:.5em)[#text(size:9pt)[
#emph[Formal verification.] The #link("https://github.com/rodrigueroland/ulyanov-bicritical-snarks/tree/main/lean")[Lean 4.36.0 certificates] verify the 66-vertex counterexample and Corollary~5. For general $k$, separate models verify the structural and flow arguments. Their identification uses the row order in Figure~1. \
#emph[AI assistance.] OpenAI’s Codex assisted in finding the counterexamples, developing the proofs, drafting the manuscript and writing the Lean formalisation.
]]

#heading(numbering:none)[References]
#set text(size:8.75pt)
#set par(leading:.39em)
#refline(1)[N. Ulyanov, Almost-#K and almost-#C connectivities for snarks, in A. Onderko
(ed.), #link("https://arxiv.org/pdf/2511.02892#page=8")[#emph[Open problems of the 33rd Workshop on Cycles and Colourings]], arXiv:2511.02892 (2025), p.~8.]
#refline(2)[M. Ghebleh, #link("https://doi.org/10.37236/768")[Circular chromatic index of generalized Blanuša snarks], #emph[Electron. J. Combin.] *15* (2008), R44.]
#refline(3)[F. Jaeger, N. Linial, C. Payan and M. Tarsi, #link("https://doi.org/10.1016/0095-8956(92)90016-Q")[Group connectivity of graphs – a nonhomogeneous analogue of nowhere-zero flow properties], #emph[J. Combin. Theory Ser. B] *56* (1992), 165–182.]
#refline(4)[E. Máčajová and M. Škoviera, #link("https://doi.org/10.1016/j.disc.2006.02.003")[Irreducible snarks of given order and cyclic connectivity], #emph[Discrete Math.] *306* (2006), 779–791.]
#refline(5)[Open Problems Hunter, #link("https://github.com/TRBF/kogaion/blob/e2f2e550a6f26e37ec695fb1cc3e6a7e454f9591/problems/ulyanov-bicritical-snarks-almost-group-connected/writeup.pdf")[Group connectivity of bicritical snarks], TRBF/kogaion, 2 Dec. 2026.]
#refline(6)[M. Han, J. Li, X. Li and M. Wang, #link("https://doi.org/10.1002/jgt.22623")[Group connectivity under 3-edge-connectivity], #emph[J. Graph Theory] *96* (2021), 438–450.]
#refline(7)[J. Li, X. Li and M. Wang, #link("https://doi.org/10.1016/j.ejc.2026.104354")[On graphs whose #{C}-connectivity varies from #{K}-connectivity], #emph[European J. Combin.] *135* (2026), 104354.]
