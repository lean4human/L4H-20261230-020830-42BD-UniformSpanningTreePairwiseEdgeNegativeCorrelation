# Pairwise negative correlation of edges in a uniform spanning tree

## Original statement

Let $T$ be a uniformly random spanning tree of a finite connected simple graph $G$. For any two distinct edges $e,f$ of $G$, $\Pr(e,f\in T)\le\Pr(e\in T)\Pr(f\in T)$.

## Source or original work

Kahn credits the pairwise result to W. T. Tutte, building on electrical network theory. Purbhoo identifies the earlier identity of Tutte. The Garden cites Tomás Feder and Milena Mihail for the stronger negative association theorem.

## Definitions and assumptions

A spanning tree is a connected acyclic edge set on all vertices of $G$. Count each such set once. An edge may be a bridge.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Negative association in uniform forests

https://www.openproblemgarden.org/op/negative_association_in_uniform_forests

Paper 6b286d1006da574868d05def / 5 / root

SHA-256: 946d88192a30cb08b55ab89804c5ca34d6f340ad5dbd1a0bc4b702ac4173a6b0

Open Problem Garden 1757, discussion, paragraph two, spanning tree sentence

Modifying the conjecture by replacing "forest" by "spanning tree" gives a true statement which was proved by Feder and Mihail [FM].
