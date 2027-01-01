import QuadraticNote.FreeLie.Embedding

/-!
# Nondegeneracy in the middle degree

Skew symmetric matrices on the space of words of length at most `m` give a representation `σ` of
the free algebra. Its trace form is definite on the degree `m` over `ℚ`, hence nondegenerate over
every field of characteristic zero (`middle_nondegenerate`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

section Trace

open Matrix

variable (d m : ℕ)

/-- Words of length at most `m`. -/
abbrev W := {l : List (Fin d) // l.length ≤ m}

noncomputable instance : Fintype (W d m) := (List.finite_length_le (Fin d) m).fintype

variable {d m}

/-- `Lᵢ - Lᵢᵀ`, where `Lᵢ` is left multiplication by the `i`-th letter. -/
def Y (R : Type*) [Ring R] (i : Fin d) : Matrix (W d m) (W d m) R :=
  Matrix.of fun p q => (if p.1 = i :: q.1 then 1 else 0) - (if q.1 = i :: p.1 then 1 else 0)

variable {K : Type*} [Field K]

local notation "x" => gen K
local notation "word" => wrd K

/-- The representation of the free algebra by skew symmetric matrices on truncated words. -/
noncomputable def σ : F K d →ₗ⁅K⁆ Matrix (W d m) (W d m) K :=
  FreeLieAlgebra.lift K (Y K)

lemma σ_x (i : Fin d) : σ (m := m) (x i : F K d) = Y K i := FreeLieAlgebra.lift_of_apply _ _

lemma σ_lie_x (i : Fin d) (u : F K d) :
    σ (m := m) ⁅x i, u⁆ = Y K i * σ u - σ u * Y K i := by
  rw [LieHom.map_lie, σ_x, LieRing.of_associative_ring_bracket]

/-- The entries of `M` raise length by at most `n`, and those raising it by `n` are given by `f`. -/
def Top (n : ℕ) (M : Matrix (W d m) (W d m) K) (f : T K d) : Prop :=
  (∀ p q : W d m, q.1.length + n < p.1.length → M p q = 0) ∧
  (∀ p q : W d m, q.1.length + n = p.1.length → ∀ a, p.1 = a ++ q.1 →
    M p q = f.coeff (FreeMonoid.ofList a)) ∧
  (∀ p q : W d m, q.1.length + n = p.1.length → ¬ q.1 <:+ p.1 → M p q = 0)

lemma Y_mul_apply (i : Fin d) (M : Matrix (W d m) (W d m) K) (p q : W d m)
    (hz : ∀ r : W d m, r.1 = i :: p.1 → M r q = 0) :
    (Y K i * M : Matrix (W d m) (W d m) K) p q = if _h : p.1.head? = some i then
      M ⟨p.1.tail, by have := p.2; simp; omega⟩ q else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · have hp : p.1 = i :: p.1.tail := (List.cons_head?_tail h).symm
    rw [Finset.sum_eq_single ⟨p.1.tail, by have := p.2; simp; omega⟩]
    · simp only [Y, of_apply]
      rw [ite_eq_left hp, ite_eq_right, sub_zero, one_mul]
      intro e
      have := congrArg List.length e
      simp at this
    · intro r _ hr
      simp only [Y, of_apply]
      by_cases h2 : r.1 = i :: p.1
      · rw [hz r h2, mul_zero]
      · rw [ite_eq_right h2, ite_eq_right, sub_zero, zero_mul]
        intro e
        apply hr
        ext1
        exact (List.cons.inj (hp.symm.trans e)).2.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Y, of_apply]
    by_cases h2 : r.1 = i :: p.1
    · rw [hz r h2, mul_zero]
    · rw [ite_eq_right h2, ite_eq_right, sub_zero, zero_mul]
      intro e
      exact h (by rw [e]; rfl)

lemma mul_Y_apply (i : Fin d) (M : Matrix (W d m) (W d m) K) (p q : W d m)
    (hq : (i :: q.1).length ≤ m) (hz : ∀ r : W d m, q.1 = i :: r.1 → M p r = 0) :
    (M * Y K i : Matrix (W d m) (W d m) K) p q = M p ⟨i :: q.1, hq⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i :: q.1, hq⟩]
  · simp only [Y, of_apply, ite_true]
    rw [ite_eq_right, sub_zero, mul_one]
    intro e
    have := congrArg List.length e
    simp at this; omega
  · intro r _ hr
    simp only [Y, of_apply]
    by_cases h2 : q.1 = i :: r.1
    · rw [hz r h2, zero_mul]
    · rw [ite_eq_right h2, ite_eq_right, sub_zero, mul_zero]
      intro e
      apply hr
      ext1
      exact e
  · exact fun h => absurd (Finset.mem_univ _) h

lemma top_x (i : Fin d) : Top (m := m) 1 (Y K i) (t i) := by
  refine ⟨fun p q h => ?_, fun p q h a ha => ?_, fun p q h hs => ?_⟩
  · simp only [Y, of_apply]
    rw [ite_eq_right, ite_eq_right, sub_zero] <;> intro e <;> have := congrArg List.length e <;>
      simp at this <;> omega
  · have hl : a.length = 1 := by
      have := congrArg List.length ha
      simp at this; omega
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hl
    simp only [Y, of_apply]
    have h2 : q.1 ≠ i :: p.1 := by
      intro e; have := congrArg List.length e; simp at this; omega
    rw [ite_eq_right h2, sub_zero, t, MonoidAlgebra.coeff_single]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left (by simpa using ha),
        show FreeMonoid.ofList [j] = FreeMonoid.of j from rfl, Finsupp.single_eq_same]
    · rw [ite_eq_right, Finsupp.single_eq_of_ne]
      · intro e
        have : [j] = [i] := congrArg FreeMonoid.toList e
        exact hj (by simpa using this)
      · rw [ha]; simpa using hj
  · simp only [Y, of_apply]
    rw [ite_eq_right, ite_eq_right, sub_zero]
    · intro e; have := congrArg List.length e; simp at this; omega
    · intro e; exact hs ⟨[i], by simp [e]⟩

lemma top_lie (i : Fin d) {n : ℕ} {M : Matrix (W d m) (W d m) K} {f : T K d}
    (hM : Top n M f) : Top (n + 1) (Y K i * M - M * Y K i) (t i * f - f * t i) := by
  obtain ⟨hz, hc, hs⟩ := hM
  -- the two products, for entries raising length by at least `n + 1`
  have e1 : ∀ p q : W d m, q.1.length + (n + 1) ≤ p.1.length →
      (Y K i * M : Matrix (W d m) (W d m) K) p q = if h : p.1.head? = some i then
        M ⟨p.1.tail, by have := p.2; simp; omega⟩ q else 0 := fun p q h =>
    Y_mul_apply i M p q fun r hr => hz r q (by rw [hr]; simp; omega)
  have e2 : ∀ p q : W d m, q.1.length + (n + 1) ≤ p.1.length →
      ∃ hq : (i :: q.1).length ≤ m, (M * Y K i : Matrix (W d m) (W d m) K) p q = M p ⟨i :: q.1, hq⟩ := by
    intro p q h
    have hq : (i :: q.1).length ≤ m := by have := p.2; simp; omega
    exact ⟨hq, mul_Y_apply i M p q hq fun r hr => hz p r (by
      have := congrArg List.length hr; simp at this; omega)⟩
  refine ⟨fun p q h => ?_, fun p q h a ha => ?_, fun p q h hsuf => ?_⟩
  · obtain ⟨hq, h2⟩ := e2 p q h.le
    rw [Matrix.sub_apply, e1 p q h.le, h2, hz p ⟨i :: q.1, hq⟩ (by simp; omega), sub_zero]
    split_ifs
    · exact hz _ _ (by simp; omega)
    · rfl
  · obtain ⟨hq, h2⟩ := e2 p q h.le
    have hal : a.length = n + 1 := by
      have := congrArg List.length ha
      simp at this; omega
    rw [Matrix.sub_apply, e1 p q h.le, h2, MonoidAlgebra.coeff_sub, sub_apply]
    congr 1
    · cases a with
      | nil => simp at hal
      | cons j a =>
        rw [t_mul_apply_cons]
        have hh : p.1.head? = some j := by rw [ha]; rfl
        by_cases hj : j = i
        · subst hj
          rw [dite_eq_left hh, ite_eq_left rfl]
          exact hc _ _ (by simp; omega) a (by simp [ha])
        · rw [dite_eq_right, ite_eq_right hj]
          rw [hh]; simpa using hj
    · rcases List.eq_nil_or_concat a with rfl | ⟨a, j, rfl⟩
      · simp at hal
      rw [List.concat_eq_append] at ha hal ⊢
      rw [mul_t_apply_append]
      have hlen : (i :: q.1).length + n = p.1.length := by simp; omega
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl]
        exact hc p ⟨j :: q.1, hq⟩ hlen a (by simp [ha])
      · rw [ite_eq_right hj]
        refine hs p ⟨i :: q.1, hq⟩ hlen ?_
        rintro ⟨b, hb⟩
        have hb' : b ++ [i] = a ++ [j] := by
          apply List.append_cancel_right (bs := q.1)
          rw [← ha, ← hb]; simp
        have := congrArg List.getLast? hb'
        simp at this
        exact hj this.symm
  · obtain ⟨hq, h2⟩ := e2 p q h.le
    have hlen : (i :: q.1).length + n = p.1.length := by simp; omega
    rw [Matrix.sub_apply, e1 p q h.le, h2,
      hs p ⟨i :: q.1, hq⟩ hlen (fun hb => hsuf ((List.suffix_cons i q.1).trans hb)), sub_zero]
    split_ifs with hh
    · refine hs _ _ (by simp; omega) fun hb => hsuf (hb.trans (List.tail_suffix _))
    · rfl

/-- The part of `σ u` raising the length by `deg u` is left multiplication by `α u`. -/
lemma top_of_mem {n : ℕ} (hn : 1 ≤ n) {u : F K d} (hu : u ∈ deg K d n) :
    Top n (σ (m := m) u) (α u) := by
  have key : ∀ l : List (Fin d), l ≠ [] →
      Top l.length (σ (m := m) (word l : F K d)) (α (word l : F K d)) := by
    refine pos_induction (P := fun n u => Top n (σ (m := m) u) (α u))
      (fun i => by rw [σ_x, α_x]; exact top_x i) ?_
    intro i n u _ _ ih
    rw [σ_lie_x, α_lie_x]
    exact top_lie i ih
  refine deg_induction (P := fun u => Top n (σ (m := m) u) (α u)) (fun l hl => ?_) ?_ ?_ ?_ hu
  · have : l ≠ [] := by rintro rfl; simp at hl; omega
    exact hl ▸ key l this
  · simp [Top]
  · intro a b ha hb
    refine ⟨fun p q h => ?_, fun p q h c hc => ?_, fun p q h hs => ?_⟩
    · simp [ha.1 p q h, hb.1 p q h]
    · simp [ha.2.1 p q h c hc, hb.2.1 p q h c hc]
    · simp [ha.2.2 p q h hs, hb.2.2 p q h hs]
  · intro c a ha
    refine ⟨fun p q h => ?_, fun p q h e he => ?_, fun p q h hs => ?_⟩
    · simp [ha.1 p q h]
    · simp [ha.2.1 p q h e he]
    · simp [ha.2.2 p q h hs]

/-- `σ` is injective on the degree `m`. -/
theorem eq_zero_of_σ [CharZero K] (hm : 1 ≤ m) {u : F K d} (hu : u ∈ deg K d m)
    (h : σ (m := m) u = 0) : u = 0 := by
  refine eq_zero_of_α hm hu (MonoidAlgebra.ext (Finsupp.ext fun w => ?_))
  obtain ⟨a, rfl⟩ : ∃ a, w = FreeMonoid.ofList a := ⟨w.toList, rfl⟩
  simp only [MonoidAlgebra.coeff_zero, zero_apply]
  by_cases ha : a.length = m
  swap
  · exact α_homogeneous hu a ha
  rw [← (top_of_mem hm hu).2.1 ⟨a, ha.le⟩ ⟨[], by simp⟩ (by simpa using ha.symm) a (by simp), h]
  rfl

/-- The matrices `σ u` are skew symmetric. -/
lemma σ_transpose (u : F K d) : (σ (m := m) u)ᵀ = - σ u := by
  let S : LieSubalgebra K (F K d) :=
    { carrier := {u | (σ (m := m) u)ᵀ = - σ u}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add, transpose_add, ha, hb, neg_add]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq] at *
        rw [map_smul, transpose_smul, ha, smul_neg]
      lie_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, transpose_sub, transpose_mul,
          transpose_mul, ha, hb]
        simp }
  refine mem_of_generators S (fun i => ?_) u
  change (σ (m := m) (x i))ᵀ = - σ (x i)
  rw [σ_x]
  ext p q
  simp [Y]

/-! ### Nondegeneracy in the middle degree: over `ℚ`, then over `K` -/

/-- The entries of `σ (word l)`, for all words `l` of length `m`. -/
noncomputable def E (R : Type*) [Field R] : Matrix (W d m × W d m) (List.Vector (Fin d) m) R :=
  Matrix.of fun pq l => σ (m := m) (wrd R l.1) pq.1 pq.2

lemma E_cast [CharZero K] : (E (d := d) (m := m) ℚ).map (Rat.castHom K) = E K := by
  have key : ∀ l : List (Fin d), (σ (m := m) (wrd ℚ l)).map (Rat.castHom K) =
      σ (wrd K l) := by
    have hY : ∀ i : Fin d, (Y (m := m) ℚ i).map (Rat.castHom K) = Y K i := by
      intro i; ext p q; simp [Y, apply_ite (Rat.cast : ℚ → K)]
    intro l
    induction l with
    | nil => simp [wrd, Matrix.map_zero]
    | cons i l ih =>
      rcases eq_or_ne l [] with rfl | hl
      · simp only [wrd, σ_x, hY]
      · rw [word_cons (K := ℚ) i hl, word_cons (K := K) i hl, σ_lie_x, σ_lie_x, ← RingHom.mapMatrix_apply,
          map_sub, map_mul, map_mul]
        simp only [RingHom.mapMatrix_apply, hY, ih]
  ext pq l
  exact congrFun (congrFun (key l.1) pq.1) pq.2

/-- Over `ℚ` the matrix `E` factors through its Gram matrix, by positivity. -/
lemma exists_factor : ∃ N : Matrix (W d m × W d m) (List.Vector (Fin d) m) ℚ,
    E (d := d) (m := m) ℚ = N * ((E (d := d) (m := m) ℚ)ᵀ * E (d := d) (m := m) ℚ) := by
  set M := E (d := d) (m := m) ℚ
  have hker : LinearMap.ker (Mᵀ * M).mulVecLin ≤ LinearMap.ker M.mulVecLin :=
    (ker_mulVecLin_transpose_mul_self M).le
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Mᵀ * M).mulVecLin).liftQ M.mulVecLin hker ∘ₗ
      (Mᵀ * M).mulVecLin.quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  refine LinearMap.ext fun v => ?_
  have := LinearMap.congr_fun hg ⟨(Mᵀ * M).mulVecLin v, LinearMap.mem_range_self _ v⟩
  simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
    LinearEquiv.coe_toLinearMap] at this
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVecLin_apply (Mᵀ * M), this,
    show (Mᵀ * M).mulVecLin.quotKerEquivRange.symm ⟨(Mᵀ * M).mulVecLin v, _⟩ =
      Submodule.Quotient.mk v from (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)]
  rfl

/-- The trace form of `σ` is nondegenerate on the degree `m`. -/
theorem middle_nondegenerate [CharZero K] (hm : 1 ≤ m) {u : F K d} (hu : u ∈ deg K d m)
    (h : ∀ v ∈ deg K d m, trace (σ (m := m) u * σ v) = 0) : u = 0 := by
  have hspan : deg K d m = Submodule.span K
      (Set.range fun l : List.Vector (Fin d) m => (word l.1 : F K d)) := by
    rw [deg]; congr 1; ext w
    exact ⟨fun ⟨l, hl, e⟩ => ⟨⟨l, hl⟩, e⟩, fun ⟨l, e⟩ => ⟨l.1, l.2, e⟩⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan ▸ hu)
  have hσ : ∀ p q, σ (m := m) u p q = (E (d := d) (m := m) K *ᵥ c) (p, q) := by
    intro p q
    simp [← hc, E, mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have hG : ((E (d := d) (m := m) K)ᵀ * E (d := d) (m := m) K) *ᵥ c = 0 := by
    ext l
    rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    have := h (word l.1) (by have := word_mem (K := K) l.1; rwa [l.2] at this)
    have hsk : σ (m := m) (word l.1 : F K d) = -(σ (word l.1))ᵀ := by
      rw [σ_transpose, neg_neg]
    rw [hsk, Matrix.mul_neg, trace_neg, neg_eq_zero] at this
    rw [← this]
    simp only [mulVec, dotProduct, transpose_apply, trace, diag, Matrix.mul_apply, Fintype.sum_prod_type,
      E, of_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm, hσ]
    rfl
  obtain ⟨N, hN⟩ := exists_factor (d := d) (m := m)
  have hN' : E (d := d) (m := m) K = N.map (Rat.castHom K) * ((E (d := d) (m := m) K)ᵀ * E (d := d) (m := m) K) := by
    have := congrArg (fun X : Matrix (W d m × W d m) (List.Vector (Fin d) m) ℚ =>
      X.map (Rat.castHom K)) hN
    simpa only [Matrix.map_mul, transpose_map, E_cast] using this
  have h0 : E (d := d) (m := m) K *ᵥ c = 0 := by
    rw [hN', ← Matrix.mulVec_mulVec, hG, mulVec_zero]
  exact eq_zero_of_σ hm hu (Matrix.ext fun p q => by rw [hσ, h0]; rfl)

end Trace

end MaximalQuadratic

end
