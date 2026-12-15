Lean certificates for Ulyanov's Problem 7.1
15 December 2026

Run the following command from this directory with Python 3 and Lean
4.36.0 (including leanchecker) available on PATH.

    python verify.py

The script copies the nine Lean sources and lean-toolchain to a fresh
temporary directory, compiles each module and replays each with leanchecker.
A nonzero exit status means a check failed. The only imported library is
Std. No catalogue, network data or Mathlib is used by the proofs. Lean
prints the axioms for the main results. "choice" in an open Classical
namespace is Classical.choice. No proof uses native_decide.

For Problem 7.1 alone the original file is sufficient. Run

    lean Ulyanov.lean

The four axiom reports at the end of that file refer to the 66-vertex
graph. The other files address the parametric arguments in the paper.

What to inspect

  Snarks.counterexample   The graph is a bicritical hypohamiltonian snark.
                          It fails almost-connectivity for both groups.
  Snarks.witnesses        The two displayed demands have zero total, the
                          same 16 nonzero positions and no realization.
  Snarks.graph_size       The vertex and edge lists enumerate exactly 66
                          vertices and 99 edges, with no repetitions.
  Snarks.lemma4           The two-fragment obstruction for any permutation
                          of the three nonzero elements in either group.

Matching the paper

The graph type Wiring describes two directed 33-cycles joined by a perfect
matching. False denotes X, true denotes Y. Positions zero are U and V.
In each copy, X visits 4,3,8,5 and Y visits 2,7,9,6. The four matching edges
are 4-9, 3-2, 8-6 and 5-7. The edge between U and V completes the matching.
Some edge orientations differ from those in the numerical certificate.
Negating the label of a reversed edge leaves its contribution unchanged.

Cubic checks the incidences against both endpoints of every edge.
LargeGirth requires the ten endpoints of walks of length at most two
without immediate reversal from each vertex to be distinct. SmallCuts
proves that every cut of size at most three has a side with at most one
vertex. Colourable uses the three incident edges at each vertex.
Bicritical quantifies over each pair of distinct deleted vertices and
compares the colours only on edges that survive both deletions.

The 66 rows of table are proposed positions on Hamilton cycles after a
single deletion. Each row has 33 X columns followed by 33 Y columns.
Rank 65 marks the missing vertex. Lean checks the ranks and traversals
and constructs a colouring for any second deletion.

Admissible quantifies over arbitrary assignments of nonzero group elements
to the edges. Divergence is incoming minus outgoing. K and C use bitwise
XOR and addition modulo four, respectively, on Fin 4.

The family, in the notation of the three-page paper

  Blocks and Closure use an ordered list of eight-entry cells. The top
  and bottom rows are 4385 and 2796. Realizes gives the eight vertex
  equations, with one shared label per matching edge. Walk identifies
  the two labels between successive copies. closes adds the edge UV
  and the last two vertex equations. A and Colour have different roles.
  A includes zero, while nz maps the three colours to nonzero labels.

  Chain.lemma2 gives equality of the two states at a neutral cell.
  Chain.obstruction rules out the first eight cells even with an arbitrary
  tail. Chain.witnessesAll uses a zero tail of length n, hence k = 8+n.
  It includes both closing demands, the zero total and the support mask.

  Probability counts assignments by repeated finite sums over the tuple
  coordinates. possible is an indicator, so multiple routings of the same
  demand do not increase its weight. Snarks.Chain.shrink fixes seven entries
  of the first cell of a triple. There
  are 4^17 assignments left. The twelve distinct forbidden assignments
  are constructed by solving for entry eight and using both rows.
  The count uses an opaque package with a proved size and counting laws
  to avoid expanding large sums. The package is defined in Blocks.lean.

  Write W for words (accepted g) k and T for allCount g k. totalCount
  proves T = 4 * (4^8)^k. With m = k/3 rounded down and D = 4^16,
  corollary5 proves W * D^m <= 4 * (D-3)^m * T. limitZero proves
  L * W <= T whenever k >= 3 * (4 * L * D), for every natural L.
  This is the reciprocal-integer form of convergence to zero.

  Critical replaces the deletion argument by local colourings. The four
  cases in bicritical are both cap vertices, one cap and one cell vertex,
  two vertices of a single cell, and vertices of two different cells.
  The clean runs before, between and after them have arbitrary lengths.
  Colouring uses stubs at a deleted vertex and imposes no constraint
  there. Restricting to surviving edges gives an ordinary colouring.
  noColour excludes a colouring of the intact chain.

  In Tours a port is the midpoint of a joining edge. Route concatenates
  local paths at equal ports, in either direction. A bag counts visits
  by cell index and local vertex number. Indices 0 through k-1 are
  copies, index k is the cap. deleted and endDeleted construct a closed
  route with exactly the specified visits after every single deletion.
  In Check, noHamilton excludes even a local labelling by the indices
  of the edges of an 8k+2 cycle, with 8k+2 assigned to unused edges.

  Rings and Geometry use parameter k-1 for a positive number k of cells.
  Both rows have length 4k+1. Index zero is the cap. The matching sends
  positions 1,2,3,4 of each top row to 3,1,4,2 of the bottom row.
  flip gives the inverse. five and otherFive give the five distinct
  vertices on each row within distance two, including the centre.
  connected tests constancy on edges. small_cuts leaves at most one
  vertex on one side of any cut of size less than four.

Scope

The single counterexample uses one edge-indexed graph throughout.
For general k the formal results use separate representations for
chains, colourings, routes, ranks and rings. Their identification by
the row order and matching above is a mathematical reading check.
There is no formal equivalence theorem between these presentations or
translation to a general graph library. The supplement is outside this
certificate. The author-review PDF describes only the original file.

Problem statement
https://arxiv.org/pdf/2511.02892#page=8

Lean's guidance on checking axioms
https://lean-lang.org/doc/reference/latest/ValidatingProofs/
