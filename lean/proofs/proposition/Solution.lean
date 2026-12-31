import Target
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic

private lemma card_ne_eq {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card {v : V // v ≠ v₀} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma det_submatrix_equiv_sq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (e₁ e₂ : α ≃ β) :
    (A.submatrix id e₁).det ^ 2 = (A.submatrix id e₂).det ^ 2 := by
  let σ : Equiv.Perm α := e₂.trans e₁.symm
  have hsub : A.submatrix id e₂ = (A.submatrix id e₁).submatrix id σ := by
    ext i j
    simp [Matrix.submatrix_apply, σ]
  rw [hsub, Matrix.det_permute']
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [mul_pow, hsign, one_mul]

private noncomputable def detSqSub {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (s : Finset n) : ℝ :=
  if hs : s.card = Fintype.card m then
    let e : m ≃ s := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hs])).symm
    (A.submatrix id (fun i => (e i : n))).det ^ 2
  else 0

private lemma detSqSub_eq_of_equiv {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {s : Finset n} (e : m ≃ s) :
    detSqSub A s = (A.submatrix id (fun i => (e i : n))).det ^ 2 := by
  have hs : s.card = Fintype.card m := by
    simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
  simp only [detSqSub, hs, ↓reduceDIte]
  let e₀ : m ≃ s := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hs])).symm
  let A' : Matrix m s ℝ := A.submatrix id Subtype.val
  exact det_submatrix_equiv_sq A' e₀ e

private lemma det_mul_transpose_eq_sum_detSqSub {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    (A * A.transpose).det = ∑ s ∈ Finset.powersetCard (Fintype.card m) (Finset.univ : Finset n),
      detSqSub A s := by
  classical
  have hstep1 : (A * A.transpose).det =
      ∑ f : m → n, (A.submatrix id f).det * ∏ i : m, A i (f i) := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    have hprod : ∀ σ : Equiv.Perm m,
        ∏ i : m, ∑ j : n, A (σ i) j * A i j =
        ∑ f : m → n, (∏ i : m, A (σ i) (f i)) * (∏ i : m, A i (f i)) := by
      intro σ
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hstep1]
  have hinj_only : ∑ f : m → n, (A.submatrix id f).det * ∏ i : m, A i (f i) =
      ∑ f ∈ Finset.univ.filter (fun f : m → n => Function.Injective f),
        (A.submatrix id f).det * ∏ i : m, A i (f i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hnot : ∃ i j : m, i ≠ j ∧ f i = f j := by
      by_contra h
      push Not at h
      exact hf fun i j hij => by_contra fun hne => h i j hne hij
    rcases hnot with ⟨i, j, hij, hfeq⟩
    have hdet0 : (A.submatrix id f).det = 0 := by
      apply Matrix.det_zero_of_column_eq hij
      intro k
      simp [Matrix.submatrix_apply, hfeq]
    simp [hdet0]
  rw [hinj_only]
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : m → n => Function.Injective f),
      Finset.image f Finset.univ ∈ Finset.powersetCard (Fintype.card m) (Finset.univ : Finset n) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hscard : s.card = Fintype.card m := (Finset.mem_powersetCard.mp hs).2
  let e : m ≃ s := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hscard])).symm
  rw [detSqSub_eq_of_equiv A e]
  have hbij :
      ∑ f ∈ (Finset.univ.filter (fun f : m → n => Function.Injective f)).filter
          (fun f => Finset.image f Finset.univ = s),
        (A.submatrix id f).det * ∏ i : m, A i (f i) =
      ∑ τ : Equiv.Perm m,
        (A.submatrix id (fun i => (e (τ i) : n))).det * ∏ i : m, A i (e (τ i) : n) := by
    symm
    refine Finset.sum_bij (fun τ _ => fun i => (e (τ i) : n)) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Subtype.val_injective.comp (e.injective.comp τ.injective), ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e (τ i)).2
      · intro hx; exact ⟨τ.symm (e.symm ⟨x, hx⟩), by simp⟩
    · intro τ₁ _ τ₂ _ h
      ext i
      have hi := congr_fun h i
      exact e.injective (Subtype.ext hi)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨hfinj, hfimg⟩
      have hmem : ∀ i : m, f i ∈ s := fun i => hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : m → m := fun i => e.symm ⟨f i, hmem i⟩
      have hginj : Function.Injective g := fun i j hij => by
        have := congr_arg e hij
        simp only [g, Equiv.apply_symm_apply, Subtype.mk.injEq] at this
        exact hfinj this
      let τ : Equiv.Perm m := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      ext i
      simp [τ, g]
    · intro τ _
      rfl
  rw [hbij]
  let M : Matrix m m ℝ := A.submatrix id (fun i => (e i : n))
  have hterm : ∀ τ : Equiv.Perm m,
      (A.submatrix id (fun i => (e (τ i) : n))).det * ∏ i : m, A i (e (τ i) : n) =
      M.det * (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : m, M.transpose (τ i) i) := by
    intro τ
    have hsub : A.submatrix id (fun i => (e (τ i) : n)) = M.submatrix id τ := rfl
    rw [hsub, Matrix.det_permute']
    simp only [M, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hdetT : ∑ τ : Equiv.Perm m, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : m, M.transpose (τ i) i = M.transpose.det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdetT, Matrix.det_transpose, sq]

private lemma exists_pair_sym2 {V : Type} (e : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = e := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨(a, b), rfl⟩

private noncomputable def orientEdge {V : Type} (e : Sym2 V) : V × V :=
  Classical.choose (exists_pair_sym2 e)

private lemma orientEdge_spec {V : Type} (e : Sym2 V) :
    s((orientEdge e).1, (orientEdge e).2) = e :=
  Classical.choose_spec (exists_pair_sym2 e)

private noncomputable def redIncMat {V : Type} [DecidableEq V] (v₀ : V)
    (orient : Sym2 V → V × V) {E : Type} (val : E → Sym2 V) :
    Matrix {v : V // v ≠ v₀} E ℝ :=
  fun v e =>
    (if v.1 = (orient (val e)).1 then (1 : ℝ) else 0) -
    (if v.1 = (orient (val e)).2 then (1 : ℝ) else 0)

private lemma not_tree_det_zero {V : Type} [Fintype V] [DecidableEq V]
    (v₀ : V) (orient : Sym2 V → V × V) (s : Finset (Sym2 V))
    (hnd : ∀ e ∈ s, ¬ e.IsDiag)
    (hor : ∀ e ∈ s, s((orient e).1, (orient e).2) = e)
    (e : {v : V // v ≠ v₀} ≃ s)
    (hnot : ¬ (SimpleGraph.fromEdgeSet (s : Set (Sym2 V))).IsTree) :
    ((redIncMat v₀ orient (fun x : s => (x : Sym2 V))).submatrix id e).det = 0 := by
  classical
  have : Nonempty V := ⟨v₀⟩
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (s : Set (Sym2 V))
  have hH_edges : H.edgeSet = (s : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Disjoint.sdiff_eq_left (Set.disjoint_iff.mpr fun x ⟨hxs, hxd⟩ => hnd x hxs hxd)
  have hcard_e : Nat.card H.edgeSet + 1 = Nat.card V := by
    rw [hH_edges, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    have hcard_s : s.card = Fintype.card {v : V // v ≠ v₀} := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    rw [hcard_s, card_ne_eq]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  have hnotconn : ¬ H.Connected := by
    intro hconn
    exact hnot (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_e⟩)
  have hex : ∃ w : V, ¬ H.Reachable v₀ w := by
    by_contra hall
    push Not at hall
    apply hnotconn
    exact ⟨fun u w => (hall u).symm.trans (hall w)⟩
  rcases hex with ⟨w, hw⟩
  have hwne : w ≠ v₀ := fun h => hw (h ▸ SimpleGraph.Reachable.rfl)
  let M : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℝ :=
    (redIncMat v₀ orient (fun x : s => (x : Sym2 V))).submatrix id e
  let c : {v : V // v ≠ v₀} → ℝ := fun v => if H.Reachable v₀ v.1 then 0 else 1
  have hcne : c ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨w, hwne⟩
    simp [c, hw] at this
  have hvm : Matrix.vecMul c M = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Matrix.submatrix_apply, id_eq,
      redIncMat]
    let ed : Sym2 V := (e j : Sym2 V)
    have hed_mem : ed ∈ s := (e j).2
    have hed_H : ed ∈ H.edgeSet := hH_edges ▸ hed_mem
    have hed_eq : s((orient ed).1, (orient ed).2) = ed := hor ed hed_mem
    have hadj : H.Adj (orient ed).1 (orient ed).2 := by
      rw [← SimpleGraph.mem_edgeSet, hed_eq]
      exact hed_H
    have hreach_iff : H.Reachable v₀ (orient ed).1 ↔ H.Reachable v₀ (orient ed).2 :=
      ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hsplit : ∀ (a : V),
        (∑ v : {v : V // v ≠ v₀}, c v * (if v.1 = a then (1 : ℝ) else 0)) =
        if H.Reachable v₀ a then 0 else 1 := by
      intro a
      by_cases ha : a = v₀
      · rw [ha]
        have hreach0 : H.Reachable v₀ v₀ := SimpleGraph.Reachable.rfl
        simp only [hreach0, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [v.2]
      · rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp [c]
        · intro v _ hv
          have hne : v.1 ≠ a := fun h => hv (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsplit]
    change (if H.Reachable v₀ (orient ed).1 then (0 : ℝ) else 1) -
      (if H.Reachable v₀ (orient ed).2 then 0 else 1) = 0
    by_cases hr : H.Reachable v₀ (orient ed).1
    · have hr2 : H.Reachable v₀ (orient ed).2 := hreach_iff.mp hr
      simp [hr, hr2]
    · have hr2 : ¬ H.Reachable v₀ (orient ed).2 := fun h => hr (hreach_iff.mpr h)
      simp [hr, hr2]
  by_contra hdet
  have hmul : Matrix.mulVec M.transpose c = 0 := by
    rw [Matrix.mulVec_transpose]
    exact hvm
  have hdetT : IsUnit M.transpose.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hc0 : c = 0 := by
    calc c = Matrix.mulVec (1 : Matrix _ _ ℝ) c := (Matrix.one_mulVec c).symm
      _ = Matrix.mulVec (M.transpose⁻¹ * M.transpose) c := by rw [Matrix.nonsing_inv_mul M.transpose hdetT]
      _ = Matrix.mulVec M.transpose⁻¹ (Matrix.mulVec M.transpose c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hcne hc0

private lemma tree_det_sq_eq_one : ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = n + 1 → ∀ (H : SimpleGraph V), H.IsTree → ∀ (v₀ : V)
    (orient : Sym2 V → V × V),
    (∀ e ∈ H.edgeSet, s((orient e).1, (orient e).2) = e) →
    ∀ (e : {v : V // v ≠ v₀} ≃ {x : Sym2 V // x ∈ H.edgeSet}),
    ((redIncMat v₀ orient Subtype.val).submatrix id e).det ^ 2 = 1 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard H _ v₀ orient _ e
    have hempty : IsEmpty {v : V // v ≠ v₀} := by
      rw [← Fintype.card_eq_zero_iff, card_ne_eq, hcard]
    simp
  | succ k ih =>
    intro V _ _ hcard H hH v₀ orient hor e
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₁, u₂, hu12, hdeg1, hdeg2⟩ := hH.exists_ne_and_degree_eq_one
    obtain ⟨x, hxne, hdegx⟩ : ∃ x : V, x ≠ v₀ ∧ H.degree x = 1 := by
      by_cases h1 : u₁ = v₀
      · exact ⟨u₂, fun h2 => hu12 (h1.trans h2.symm), hdeg2⟩
      · exact ⟨u₁, h1, hdeg1⟩
    obtain ⟨y, hadj_xy, hy_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegx
    let x' : {v : V // v ≠ v₀} := ⟨x, hxne⟩
    let ex : {ed : Sym2 V // ed ∈ H.edgeSet} := ⟨s(x, y), H.mem_edgeSet.mpr hadj_xy⟩
    have hcardV' : Fintype.card {v : V // v ≠ v₀} = k + 1 := by
      rw [card_ne_eq, hcard]; omega
    have hcardE : Fintype.card {ed : Sym2 V // ed ∈ H.edgeSet} = k + 1 := by
      rw [← Fintype.card_congr e, hcardV']
    let α₀ : Fin (k + 1) ≃ {v : V // v ≠ v₀} := (Fintype.equivFinOfCardEq hcardV').symm
    let α : Fin (k + 1) ≃ {v : V // v ≠ v₀} :=
      (Equiv.swap (0 : Fin (k + 1)) (α₀.symm x')).trans α₀
    have hα0 : α 0 = x' := by simp [α]
    let β₀ : Fin (k + 1) ≃ {ed : Sym2 V // ed ∈ H.edgeSet} := (Fintype.equivFinOfCardEq hcardE).symm
    let β : Fin (k + 1) ≃ {ed : Sym2 V // ed ∈ H.edgeSet} :=
      (Equiv.swap (0 : Fin (k + 1)) (β₀.symm ex)).trans β₀
    have hβ0 : β 0 = ex := by simp [β]
    have hdet_eq : ((redIncMat v₀ orient Subtype.val).submatrix id e).det ^ 2 =
        ((redIncMat v₀ orient Subtype.val).submatrix α β).det ^ 2 := by
      have h1 := det_submatrix_equiv_sq (redIncMat v₀ orient Subtype.val) e (α.symm.trans β)
      rw [h1]
      have h2 : (redIncMat v₀ orient Subtype.val).submatrix α β =
          ((redIncMat v₀ orient Subtype.val).submatrix id (α.symm.trans β)).submatrix α α := by
        ext i j; simp [Matrix.submatrix_apply]
      rw [h2, Matrix.det_submatrix_equiv_self]
    rw [hdet_eq]
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      (redIncMat v₀ orient Subtype.val).submatrix α β
    have hrow0 : ∀ j : Fin (k + 1), j ≠ 0 → M 0 j = 0 := by
      intro j hj
      have hne_ex : β j ≠ ex := fun h => hj (β.injective (h.trans hβ0.symm))
      simp only [M, Matrix.submatrix_apply, hα0, redIncMat, x']
      have hx_not_mem : x ∉ (β j : Sym2 V) := by
        intro hmem
        have hbj_mem : (β j : Sym2 V) ∈ H.edgeSet := (β j).2
        obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hmem
        have hadj_xz : H.Adj x z := by
          rw [← SimpleGraph.mem_edgeSet, ← hz]; exact hbj_mem
        have hzy : z = y := hy_uniq z hadj_xz
        apply hne_ex
        apply Subtype.ext
        rw [hz, hzy]
      have hor_bj := hor (β j).1 (β j).2
      have hne1 : x ≠ (orient (β j).1).1 := by
        intro h; apply hx_not_mem; rw [← hor_bj, h]; exact Sym2.mem_mk_left _ _
      have hne2 : x ≠ (orient (β j).1).2 := by
        intro h; apply hx_not_mem; rw [← hor_bj, h]; exact Sym2.mem_mk_right _ _
      simp [hne1, hne2]
    have hM00_sq : M 0 0 ^ 2 = 1 := by
      simp only [M, Matrix.submatrix_apply, hα0, hβ0, redIncMat, x', ex]
      have hor_ex : s((orient s(x, y)).1, (orient s(x, y)).2) = s(x, y) :=
        hor s(x, y) (H.mem_edgeSet.mpr hadj_xy)
      have hne_xy : x ≠ y := hadj_xy.ne
      rcases Sym2.eq_iff.mp hor_ex with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hne_xy]
      · simp [h1, h2, hne_xy]
    have hdet_exp : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row M 0]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [Fin.succAbove_zero]
      · intro j _ hj
        simp [hrow0 j hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdet_exp, mul_pow, hM00_sq, one_mul]
    let W := {v : V // v ≠ x}
    let H' : SimpleGraph W := H.induce {x}ᶜ
    have hH'_tree : H'.IsTree :=
      ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hdegx, hH.isAcyclic.induce _⟩
    have hcardW : Fintype.card W = k + 1 := by
      rw [card_ne_eq, hcard]; omega
    let v₀' : W := ⟨v₀, hxne.symm⟩
    let α' : Fin k ≃ {w : W // w ≠ v₀'} :=
      { toFun := fun i =>
          have h1 : (α i.succ).1 ≠ x := fun h =>
            Fin.succ_ne_zero i (α.injective (hα0 ▸ Subtype.ext h))
          ⟨⟨(α i.succ).1, h1⟩, fun h => (α i.succ).2 (congr_arg Subtype.val h)⟩
        invFun := fun w =>
          have h0 : α.symm ⟨w.1.1, fun h => w.2 (Subtype.ext h)⟩ ≠ 0 := by
            intro h
            have := congr_arg α h
            simp only [Equiv.apply_symm_apply, hα0, x', Subtype.mk.injEq] at this
            exact w.1.2 this
          (α.symm ⟨w.1.1, fun h => w.2 (Subtype.ext h)⟩).pred h0
        left_inv := fun i => by simp
        right_inv := fun w => by
          apply Subtype.ext; apply Subtype.ext
          have h0 : α.symm ⟨w.1.1, fun h => w.2 (Subtype.ext h)⟩ ≠ 0 := by
            intro h
            have := congr_arg α h
            simp only [Equiv.apply_symm_apply, hα0, x', Subtype.mk.injEq] at this
            exact w.1.2 this
          have := congr_arg (fun t => (α t).1) (Fin.succ_pred _ h0)
          simp }
    let orient' : Sym2 W → W × W := fun ed =>
      let p := orient (ed.map Subtype.val)
      if h : p.1 ≠ x ∧ p.2 ≠ x then (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else (v₀', v₀')
    have hor' : ∀ ed ∈ H'.edgeSet, s((orient' ed).1, (orient' ed).2) = ed := by
      intro ed hed
      induction ed using Sym2.ind with
      | _ a b =>
        have hadj_ab : H.Adj a.1 b.1 := H'.mem_edgeSet.mp hed
        have hspec := hor s(a.1, b.1) (H.mem_edgeSet.mpr hadj_ab)
        have hne : (orient s(a.1, b.1)).1 ≠ x ∧ (orient s(a.1, b.1)).2 ≠ x := by
          rcases Sym2.eq_iff.mp hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by rw [h1]; exact a.2, by rw [h2]; exact b.2⟩
          · exact ⟨by rw [h1]; exact b.2, by rw [h2]; exact a.2⟩
        have hor'_ab : orient' s(a, b) = (⟨(orient s(a.1, b.1)).1, hne.1⟩, ⟨(orient s(a.1, b.1)).2, hne.2⟩) := by
          dsimp only [orient']
          simp [hne]
        rw [hor'_ab]
        apply Sym2.map.injective Subtype.val_injective
        exact hspec
    have hbj_not_x : ∀ j : Fin k, x ∉ (β j.succ : Sym2 V) := by
      intro j hmem
      have hne_ex : β j.succ ≠ ex := fun h =>
        Fin.succ_ne_zero j (β.injective (h.trans hβ0.symm))
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hmem
      have hadj_xz : H.Adj x z := by
        rw [← SimpleGraph.mem_edgeSet, ← hz]; exact (β j.succ).2
      have hzy : z = y := hy_uniq z hadj_xz
      exact hne_ex (Subtype.ext (hz.trans (by rw [hzy])))
    let toH'Edge : Fin k → {ed : Sym2 W // ed ∈ H'.edgeSet} := fun j =>
      let p := orient (β j.succ).1
      have hspec := hor (β j.succ).1 (β j.succ).2
      have h1 : p.1 ≠ x := fun h => hbj_not_x j (hspec ▸ h ▸ Sym2.mem_mk_left _ _)
      have h2 : p.2 ≠ x := fun h => hbj_not_x j (hspec ▸ h ▸ Sym2.mem_mk_right _ _)
      have hadj_p : H.Adj p.1 p.2 := by
        rw [← SimpleGraph.mem_edgeSet, hspec]; exact (β j.succ).2
      ⟨s(⟨p.1, h1⟩, ⟨p.2, h2⟩), hadj_p⟩
    have htoH'_map : ∀ j : Fin k, (toH'Edge j).1.map Subtype.val = (β j.succ).1 := by
      intro j
      exact hor (β j.succ).1 (β j.succ).2
    have htoH'_inj : Function.Injective toH'Edge := by
      intro j₁ j₂ h
      have hmap := congr_arg (fun t : {ed : Sym2 W // ed ∈ H'.edgeSet} => t.1.map Subtype.val) h
      rw [htoH'_map, htoH'_map] at hmap
      exact Fin.succ_injective _ (β.injective (Subtype.ext hmap))
    have hcardE' : Fintype.card {ed : Sym2 W // ed ∈ H'.edgeSet} = k := by
      have h1 := hH'_tree.card_edgeFinset
      rw [SimpleGraph.edgeFinset_card, hcardW] at h1
      have h2 : Fintype.card {ed : Sym2 W // ed ∈ H'.edgeSet} = Fintype.card ↑H'.edgeSet :=
        Fintype.card_congr (Equiv.refl _)
      omega
    let β' : Fin k ≃ {ed : Sym2 W // ed ∈ H'.edgeSet} :=
      Equiv.ofBijective toH'Edge
        ((Fintype.bijective_iff_injective_and_card toH'Edge).mpr ⟨htoH'_inj, by simp [hcardE']⟩)
    have hsub_eq : M.submatrix Fin.succ Fin.succ =
        (redIncMat v₀' orient' Subtype.val).submatrix α' β' := by
      ext i j
      have hmap := htoH'_map j
      have hspec := hor (β j.succ).1 (β j.succ).2
      have h1 : (orient (β j.succ).1).1 ≠ x :=
        fun h => hbj_not_x j (hspec ▸ h ▸ Sym2.mem_mk_left _ _)
      have h2 : (orient (β j.succ).1).2 ≠ x :=
        fun h => hbj_not_x j (hspec ▸ h ▸ Sym2.mem_mk_right _ _)
      have hor'_val : orient' (β' j).1 = (⟨(orient (β j.succ).1).1, h1⟩, ⟨(orient (β j.succ).1).2, h2⟩) := by
        have hβ' : (β' j).1 = (toH'Edge j).1 := rfl
        rw [hβ']
        dsimp only [orient']
        rw [hmap]
        simp [h1, h2]
      simp only [M, Matrix.submatrix_apply, redIncMat, hor'_val]
      have hα'_val : ((α' i).1 : W).1 = (α i.succ).1 := rfl
      have hiff1 : ((α' i).1 : W) = ⟨(orient (β j.succ).1).1, h1⟩ ↔ (α i.succ).1 = (orient (β j.succ).1).1 := by
        rw [Subtype.ext_iff, hα'_val]
      have hiff2 : ((α' i).1 : W) = ⟨(orient (β j.succ).1).2, h2⟩ ↔ (α i.succ).1 = (orient (β j.succ).1).2 := by
        rw [Subtype.ext_iff, hα'_val]
      simp only [hiff1, hiff2]
    rw [hsub_eq]
    have hih := ih hcardW H' hH'_tree v₀' orient' hor' (α'.symm.trans β')
    have hreidx : (redIncMat v₀' orient' Subtype.val).submatrix α' β' =
        ((redIncMat v₀' orient' Subtype.val).submatrix id (α'.symm.trans β')).submatrix α' α' := by
      ext i j; simp [Matrix.submatrix_apply]
    rw [hreidx, Matrix.det_submatrix_equiv_self]
    exact hih

private noncomputable def avoidCount {V : Type} (G : SimpleGraph V) (D : Set (Sym2 V)) : ℕ :=
  {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ Disjoint T D}.ncard

private lemma det_reduced_laplacian_avoid {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] (v₀ : V) (D : Finset (Sym2 V)) :
    let E_D := {e : Sym2 V // e ∈ G.edgeSet ∧ e ∉ D}
    let A : Matrix {v : V // v ≠ v₀} E_D ℝ := redIncMat v₀ orientEdge Subtype.val
    (A * A.transpose).det = (avoidCount G (D : Set (Sym2 V)) : ℝ) := by
  classical
  intro E_D A
  rw [det_mul_transpose_eq_sum_detSqSub A]
  have hterm : ∀ s ∈ Finset.powersetCard (Fintype.card {v : V // v ≠ v₀}) (Finset.univ : Finset E_D),
      detSqSub A s =
      if (SimpleGraph.fromEdgeSet ((s.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))).IsTree
      then 1 else 0 := by
    intro s hs
    have hscard : s.card = Fintype.card {v : V // v ≠ v₀} := (Finset.mem_powersetCard.mp hs).2
    let e : {v : V // v ≠ v₀} ≃ s :=
      (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hscard])).symm
    rw [detSqSub_eq_of_equiv A e]
    let s' : Finset (Sym2 V) := s.image Subtype.val
    let e_img : s ≃ s' :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
        invFun := fun y =>
          have hy := Finset.mem_image.mp y.2
          ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val x.2))).2
        right_inv := fun y => by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
    have hsub_eq : A.submatrix id (fun i => (e i : E_D)) =
        (redIncMat v₀ orientEdge (fun x : s' => (x : Sym2 V))).submatrix id (e.trans e_img) := by
      ext i j; rfl
    rw [hsub_eq]
    have hnd : ∀ ed ∈ s', ¬ ed.IsDiag := by
      intro ed hed
      rcases Finset.mem_image.mp hed with ⟨x, _, rfl⟩
      exact G.not_isDiag_of_mem_edgeSet x.2.1
    have hor : ∀ ed ∈ s', s((orientEdge ed).1, (orientEdge ed).2) = ed :=
      fun ed _ => orientEdge_spec ed
    change _ = if (SimpleGraph.fromEdgeSet (s' : Set (Sym2 V))).IsTree then (1 : ℝ) else 0
    by_cases hT : (SimpleGraph.fromEdgeSet (s' : Set (Sym2 V))).IsTree
    · simp only [hT, ↓reduceIte]
      let H : SimpleGraph V := SimpleGraph.fromEdgeSet (s' : Set (Sym2 V))
      have hH_edges : H.edgeSet = (s' : Set (Sym2 V)) := by
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact Disjoint.sdiff_eq_left (Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ => hnd x hx1 hx2)
      let eH : {v : V // v ≠ v₀} ≃ {x : Sym2 V // x ∈ H.edgeSet} :=
        (e.trans e_img).trans (Equiv.subtypeEquivRight (fun x => by simp [hH_edges]))
      have hcardV : Fintype.card V = (Fintype.card V - 1) + 1 := by
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      have hsub2 : (redIncMat v₀ orientEdge (fun x : s' => (x : Sym2 V))).submatrix id (e.trans e_img) =
          (redIncMat v₀ orientEdge Subtype.val).submatrix id eH := by
        ext i j; rfl
      rw [hsub2]
      exact tree_det_sq_eq_one (Fintype.card V - 1) hcardV H hT v₀ orientEdge
        (fun ed _ => orientEdge_spec ed) eH
    · simp only [hT, ↓reduceIte]
      rw [not_tree_det_zero v₀ orientEdge s' hnd hor (e.trans e_img) hT, zero_pow two_ne_zero]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_boole]
  norm_cast
  let P := (Finset.powersetCard (Fintype.card {v : V // v ≠ v₀}) (Finset.univ : Finset E_D)).filter
    (fun s => (SimpleGraph.fromEdgeSet ((s.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))).IsTree)
  let fImg : Finset E_D → Set (Sym2 V) :=
    fun s => ((s.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))
  let Q : Set (Set (Sym2 V)) :=
    {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ Disjoint T (D : Set (Sym2 V))}
  have hQ_eq : Q = ((P.image fImg : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) := by
    ext T
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, P, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Q, Set.mem_ofPred_eq, fImg]
    constructor
    · rintro ⟨hTsub, hTtree, hTdisj⟩
      let s : Finset E_D := Finset.univ.filter (fun x : E_D => x.1 ∈ T)
      have hsimg : ((s.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V)) = T := by
        ext ed
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, s, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hed
          have hedG : ed ∈ G.edgeSet := hTsub hed
          have hedD : ed ∉ D := fun hD => Set.disjoint_left.mp hTdisj hed hD
          exact ⟨⟨ed, hedG, hedD⟩, hed, rfl⟩
      have hscard : s.card = Fintype.card {v : V // v ≠ v₀} := by
        have hH_edges : (SimpleGraph.fromEdgeSet T).edgeSet = T := by
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          exact Disjoint.sdiff_eq_left
            (Set.disjoint_iff.mpr fun x ⟨hxT, hxd⟩ => G.not_isDiag_of_mem_edgeSet (hTsub hxT) hxd)
        have h1 := hTtree.card_edgeFinset
        rw [SimpleGraph.edgeFinset_card] at h1
        have h2 : Fintype.card (SimpleGraph.fromEdgeSet T).edgeSet = s.card := by
          rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', hH_edges, ← hsimg,
            Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
        rw [h2] at h1
        rw [card_ne_eq]
        omega
      exact ⟨s, ⟨hscard, by rwa [← Finset.coe_image, hsimg]⟩, by rwa [← Finset.coe_image]⟩
    · rintro ⟨s, ⟨_, hTtree⟩, rfl⟩
      refine ⟨?_, hTtree, ?_⟩
      · intro ed hed
        simp only [Set.mem_image, Finset.mem_coe] at hed
        rcases hed with ⟨x, _, rfl⟩
        exact x.2.1
      · rw [Set.disjoint_left]
        intro ed hed hD
        simp only [Set.mem_image, Finset.mem_coe] at hed
        rcases hed with ⟨x, _, rfl⟩
        exact x.2.2 hD
  have hinj_img : Set.InjOn fImg (P : Set (Finset E_D)) := by
    intro s₁ _ s₂ _ h
    have h' : s₁.image Subtype.val = s₂.image Subtype.val := Finset.coe_injective h
    ext x
    have hx : x.1 ∈ s₁.image Subtype.val ↔ x.1 ∈ s₂.image Subtype.val := by rw [h']
    simpa [Finset.mem_image, Subtype.val_injective.eq_iff] using hx
  change P.card = Q.ncard
  rw [hQ_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj_img]

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ G e f hconn he hf hef
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let E := {x : Sym2 V // x ∈ G.edgeSet}
  let A : Matrix {v : V // v ≠ v₀} E ℝ := redIncMat v₀ orientEdge Subtype.val
  let M : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℝ := A * A.transpose
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have havoid_det : ∀ D : Finset (Sym2 V),
      let E_D := {x : Sym2 V // x ∈ G.edgeSet ∧ x ∉ D}
      let A_D : Matrix {v : V // v ≠ v₀} E_D ℝ := redIncMat v₀ orientEdge Subtype.val
      (A_D * A_D.transpose).det = (avoidCount G (D : Set (Sym2 V)) : ℝ) :=
    fun D => det_reduced_laplacian_avoid G v₀ D
  have hgarden_empty : avoidCount G (∅ : Set (Sym2 V)) = gardenCount G ∅ := by
    simp [avoidCount, gardenCount]
  have hM_det : M.det = (gardenCount G ∅ : ℝ) := by
    have h0 := havoid_det ∅
    simp only [Finset.coe_empty, hgarden_empty] at h0
    let E0 := {x : Sym2 V // x ∈ G.edgeSet ∧ x ∉ (∅ : Finset (Sym2 V))}
    let A0 : Matrix {v : V // v ≠ v₀} E0 ℝ := redIncMat v₀ orientEdge Subtype.val
    let e0 : E0 ≃ E := Equiv.subtypeEquivRight (fun x => by simp)
    have hmul : M = A0 * A0.transpose := by
      ext i j
      simp only [M, A0, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Equiv.sum_comp e0]
      rfl
    rw [hmul]
    exact h0
  have hpos_nat : 0 < gardenCount G ∅ := by
    obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
    have hmem : T.edgeSet ∈ {S : Set (Sym2 V) | S ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet S).IsTree ∧ ∅ ⊆ S} := by
      refine ⟨SimpleGraph.edgeSet_mono hTle, ?_, Set.empty_subset _⟩
      rwa [SimpleGraph.fromEdgeSet_edgeSet]
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨T.edgeSet, hmem⟩
  have hM_det_pos : (0 : ℝ) < M.det := by
    rw [hM_det]; exact_mod_cast hpos_nat
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hM_det_pos)
  have hMinv_symm : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM_symm.eq]
  let xe : {v : V // v ≠ v₀} → ℝ := fun v => A v ⟨e, he⟩
  let xf : {v : V // v ≠ v₀} → ℝ := fun v => A v ⟨f, hf⟩
  let a : ℝ := dotProduct xe (Matrix.mulVec M⁻¹ xe)
  let b : ℝ := dotProduct xf (Matrix.mulVec M⁻¹ xf)
  let c : ℝ := dotProduct xe (Matrix.mulVec M⁻¹ xf)
  have hc_symm : dotProduct xf (Matrix.mulVec M⁻¹ xe) = c := by
    calc dotProduct xf (Matrix.mulVec M⁻¹ xe)
        = dotProduct (Matrix.vecMul xf M⁻¹) xe := Matrix.dotProduct_mulVec xf M⁻¹ xe
      _ = dotProduct (Matrix.mulVec M⁻¹.transpose xf) xe := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct (Matrix.mulVec M⁻¹ xf) xe := by rw [hMinv_symm.eq]
      _ = dotProduct xe (Matrix.mulVec M⁻¹ xf) := dotProduct_comm _ _
  have havoid_single : ∀ (g : Sym2 V) (hg : g ∈ G.edgeSet),
      (avoidCount G ({g} : Set (Sym2 V)) : ℝ) =
      M.det * (1 - dotProduct (fun v => A v ⟨g, hg⟩) (Matrix.mulVec M⁻¹ (fun v => A v ⟨g, hg⟩))) := by
    intro g hg
    have h1 := havoid_det {g}
    simp only [Finset.coe_singleton] at h1
    let Eg := {x : Sym2 V // x ∈ G.edgeSet ∧ x ∉ ({g} : Finset (Sym2 V))}
    let Ag : Matrix {v : V // v ≠ v₀} Eg ℝ := redIncMat v₀ orientEdge Subtype.val
    let U : Matrix {v : V // v ≠ v₀} Unit ℝ := fun v _ => A v ⟨g, hg⟩
    have hdiff : Ag * Ag.transpose = M + (-U) * U.transpose := by
      ext i j
      rw [Matrix.neg_mul]
      simp only [M, Ag, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_unique]
      simp only [U]
      have hsplit : ∑ x : E, A i x * A j x =
          (∑ x ∈ Finset.univ.filter (fun x : E => x.1 ≠ g), A i x * A j x) +
          A i ⟨g, hg⟩ * A j ⟨g, hg⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨g, hg⟩ : E)), add_comm]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
          ne_eq, Subtype.ext_iff]
      rw [hsplit]
      have hsum_eq : ∑ x : Eg, redIncMat v₀ orientEdge Subtype.val i x * redIncMat v₀ orientEdge Subtype.val j x =
          ∑ x ∈ Finset.univ.filter (fun x : E => x.1 ≠ g), A i x * A j x := by
        refine Finset.sum_bij (fun x _ => (⟨x.1, x.2.1⟩ : E)) ?_ ?_ ?_ ?_
        · intro x _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.notMem_singleton.mp x.2.2
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (congr_arg (fun t : E => t.1) h)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨⟨x.1, x.2, Finset.notMem_singleton.mpr hx⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      ring
    rw [← h1, hdiff, Matrix.det_add_mul (-U) U.transpose hM_unit]
    congr 1
    rw [Matrix.det_unique, Matrix.mul_neg]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.neg_apply, dotProduct, Matrix.mulVec]
    rw [← sub_eq_add_neg]
    congr 1
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [U]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have havoid_e : (avoidCount G ({e} : Set (Sym2 V)) : ℝ) = M.det * (1 - a) :=
    havoid_single e he
  have havoid_f : (avoidCount G ({f} : Set (Sym2 V)) : ℝ) = M.det * (1 - b) :=
    havoid_single f hf
  have havoid_ef : (avoidCount G ({e, f} : Set (Sym2 V)) : ℝ) =
      M.det * ((1 - a) * (1 - b) - c ^ 2) := by
    have h1 := havoid_det {e, f}
    simp only [Finset.coe_insert, Finset.coe_singleton] at h1
    let Eef := {x : Sym2 V // x ∈ G.edgeSet ∧ x ∉ ({e, f} : Finset (Sym2 V))}
    let Aef : Matrix {v : V // v ≠ v₀} Eef ℝ := redIncMat v₀ orientEdge Subtype.val
    let X : Matrix {v : V // v ≠ v₀} (Fin 2) ℝ := fun v k => if k = 0 then xe v else xf v
    have hdiff : Aef * Aef.transpose = M + (-X) * X.transpose := by
      ext i j
      rw [Matrix.neg_mul]
      simp only [M, Aef, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      rw [Fin.sum_univ_two]
      have hX0 : ∀ v, X v 0 = xe v := fun v => by simp [X]
      have hX1 : ∀ v, X v 1 = xf v := fun v => by simp [X]
      rw [hX0, hX0, hX1, hX1]
      have hne_sub : (⟨f, hf⟩ : E) ≠ ⟨e, he⟩ := fun h => hef (congr_arg Subtype.val h).symm
      have hsplit : ∑ x : E, A i x * A j x =
          (∑ x ∈ Finset.univ.filter (fun x : E => x.1 ≠ e ∧ x.1 ≠ f), A i x * A j x) +
          A i ⟨e, he⟩ * A j ⟨e, he⟩ + A i ⟨f, hf⟩ * A j ⟨f, hf⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e, he⟩ : E))]
        have hmem_f : (⟨f, hf⟩ : E) ∈ Finset.univ.erase (⟨e, he⟩ : E) :=
          Finset.mem_erase.mpr ⟨hne_sub, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem_f]
        have hfilt : (Finset.univ.erase (⟨e, he⟩ : E)).erase ⟨f, hf⟩ =
            Finset.univ.filter (fun x : E => x.1 ≠ e ∧ x.1 ≠ f) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
            ne_eq, Subtype.ext_iff]
          tauto
        rw [hfilt]
        ring
      rw [hsplit]
      have hsum_eq : ∑ x : Eef, redIncMat v₀ orientEdge Subtype.val i x * redIncMat v₀ orientEdge Subtype.val j x =
          ∑ x ∈ Finset.univ.filter (fun x : E => x.1 ≠ e ∧ x.1 ≠ f), A i x * A j x := by
        refine Finset.sum_bij (fun x _ => (⟨x.1, x.2.1⟩ : E)) ?_ ?_ ?_ ?_
        · intro x _
          have hx := x.2.2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [hx]
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (congr_arg (fun t : E => t.1) h)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨⟨x.1, x.2, by simp [hx]⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      simp only [xe, xf]
      ring
    rw [← h1, hdiff, Matrix.det_add_mul (-X) X.transpose hM_unit]
    congr 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := 1 + X.transpose * M⁻¹ * (-X)
    change N.det = (1 - a) * (1 - b) - c ^ 2
    rw [Matrix.det_fin_two]
    have hentry : ∀ (p q : Fin 2),
        (X.transpose * M⁻¹ * (-X)) p q = -(dotProduct (fun v => X v p) (Matrix.mulVec M⁻¹ (fun v => X v q))) := by
      intro p q
      rw [Matrix.mul_neg]
      simp only [Matrix.neg_apply, dotProduct, Matrix.mulVec]
      congr 1
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have h00 : N 0 0 = 1 - a := by
      simp only [N, Matrix.add_apply, Matrix.one_apply_eq, hentry 0 0, X, ↓reduceIte, a]
      ring
    have h11 : N 1 1 = 1 - b := by
      simp only [N, Matrix.add_apply, Matrix.one_apply_eq, hentry 1 1, X,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, b]
      ring
    have h01 : N 0 1 = -c := by
      simp only [N, Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        hentry 0 1, X, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, c]
      ring
    have h10 : N 1 0 = -c := by
      simp only [N, Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        hentry 1 0, X, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hc_symm]
      ring
    rw [h00, h11, h01, h10]
    ring
  let Ω : Finset (Set (Sym2 V)) :=
    Finset.univ.filter (fun T : Set (Sym2 V) => T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree)
  have hΩ_mem : ∀ T, T ∈ Ω ↔ T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree := by
    intro T; simp [Ω]
  have hgc_empty : gardenCount G ∅ = Ω.card := by
    have : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ ∅ ⊆ T} =
        (Ω : Set (Set (Sym2 V))) := by
      ext T; simp [hΩ_mem]
    rw [gardenCount, this, Set.ncard_coe_finset]
  have hgc_e : gardenCount G {e} = (Ω.filter (fun T => e ∈ T)).card := by
    have : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ {e} ⊆ T} =
        ((Ω.filter (fun T => e ∈ T) : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) := by
      ext T; simp [hΩ_mem, and_assoc]
    rw [gardenCount, this, Set.ncard_coe_finset]
  have hgc_f : gardenCount G {f} = (Ω.filter (fun T => f ∈ T)).card := by
    have : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ {f} ⊆ T} =
        ((Ω.filter (fun T => f ∈ T) : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) := by
      ext T; simp [hΩ_mem, and_assoc]
    rw [gardenCount, this, Set.ncard_coe_finset]
  have hgc_ef : gardenCount G {e, f} = (Ω.filter (fun T => e ∈ T ∧ f ∈ T)).card := by
    have : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ {e, f} ⊆ T} =
        ((Ω.filter (fun T => e ∈ T ∧ f ∈ T) : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) := by
      ext T; simp [hΩ_mem, Set.insert_subset_iff, and_assoc]
    rw [gardenCount, this, Set.ncard_coe_finset]
  have hav_e : avoidCount G {e} = (Ω.filter (fun T => e ∉ T)).card := by
    have : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ Disjoint T {e}} =
        ((Ω.filter (fun T => e ∉ T) : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) := by
      ext T; simp [hΩ_mem, and_assoc]
    rw [avoidCount, this, Set.ncard_coe_finset]
  have hav_f : avoidCount G {f} = (Ω.filter (fun T => f ∉ T)).card := by
    have : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ Disjoint T {f}} =
        ((Ω.filter (fun T => f ∉ T) : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) := by
      ext T; simp [hΩ_mem, and_assoc]
    rw [avoidCount, this, Set.ncard_coe_finset]
  have hav_ef : avoidCount G {e, f} = (Ω.filter (fun T => e ∉ T ∧ f ∉ T)).card := by
    have : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree ∧ Disjoint T {e, f}} =
        ((Ω.filter (fun T => e ∉ T ∧ f ∉ T) : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) := by
      ext T; simp [hΩ_mem, Set.disjoint_insert_right, and_assoc]
    rw [avoidCount, this, Set.ncard_coe_finset]
  have hie_e : gardenCount G {e} + avoidCount G {e} = gardenCount G ∅ := by
    rw [hgc_e, hav_e, hgc_empty]
    exact Finset.card_filter_add_card_filter_not _
  have hie_f : gardenCount G {f} + avoidCount G {f} = gardenCount G ∅ := by
    rw [hgc_f, hav_f, hgc_empty]
    exact Finset.card_filter_add_card_filter_not _
  have hie_ef : avoidCount G {e, f} + gardenCount G {e} + gardenCount G {f} =
      gardenCount G ∅ + gardenCount G {e, f} := by
    rw [hav_ef, hgc_e, hgc_f, hgc_empty, hgc_ef]
    have h1 : (Ω.filter (fun T => e ∉ T ∧ f ∉ T)).card + (Ω.filter (fun T => e ∈ T ∨ f ∈ T)).card = Ω.card := by
      have : Ω.filter (fun T => ¬ (e ∈ T ∨ f ∈ T)) = Ω.filter (fun T => e ∉ T ∧ f ∉ T) := by
        ext T; simp [not_or]
      rw [← this, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have h2 : (Ω.filter (fun T => e ∈ T ∨ f ∈ T)).card + (Ω.filter (fun T => e ∈ T ∧ f ∈ T)).card =
        (Ω.filter (fun T => e ∈ T)).card + (Ω.filter (fun T => f ∈ T)).card := by
      have hu : Ω.filter (fun T => e ∈ T ∨ f ∈ T) =
          Ω.filter (fun T => e ∈ T) ∪ Ω.filter (fun T => f ∈ T) := by
        ext T; simp [Finset.mem_union]; tauto
      have hi : Ω.filter (fun T => e ∈ T ∧ f ∈ T) =
          Ω.filter (fun T => e ∈ T) ∩ Ω.filter (fun T => f ∈ T) := by
        ext T; simp [Finset.mem_inter]; tauto
      rw [hu, hi]
      exact Finset.card_union_add_card_inter _ _
    omega
  have hge_real : (gardenCount G {e} : ℝ) = M.det * a := by
    have h : (gardenCount G {e} : ℝ) + (avoidCount G {e} : ℝ) = M.det := by
      rw [hM_det]; exact_mod_cast hie_e
    linarith [havoid_e]
  have hgf_real : (gardenCount G {f} : ℝ) = M.det * b := by
    have h : (gardenCount G {f} : ℝ) + (avoidCount G {f} : ℝ) = M.det := by
      rw [hM_det]; exact_mod_cast hie_f
    linarith [havoid_f]
  have hgef_real : (gardenCount G {e, f} : ℝ) = M.det * (a * b - c ^ 2) := by
    have h : (avoidCount G {e, f} : ℝ) + (gardenCount G {e} : ℝ) + (gardenCount G {f} : ℝ) =
        M.det + (gardenCount G {e, f} : ℝ) := by
      rw [hM_det]; exact_mod_cast hie_ef
    linarith [havoid_ef, hge_real, hgf_real]
  have hfinal_real : (gardenCount G {e, f} : ℝ) * (gardenCount G ∅ : ℝ) ≤
      (gardenCount G {e} : ℝ) * (gardenCount G {f} : ℝ) := by
    rw [← hM_det, hgef_real, hge_real, hgf_real]
    have hsq : 0 ≤ (M.det * c) ^ 2 := sq_nonneg _
    nlinarith
  exact_mod_cast hfinal_real
