import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

noncomputable def gardenCount {V : Type} (G : SimpleGraph V) (S : Set (Sym2 V)) : ℕ :=
  {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ S ⊆ T}.ncard

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    G.Connected → e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
    gardenCount G {e, f} * gardenCount G ∅ ≤ gardenCount G {e} * gardenCount G {f}
