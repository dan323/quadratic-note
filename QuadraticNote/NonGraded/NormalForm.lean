import QuadraticNote.NonGraded.TopForm

/-!
# The normal form

All terms of degree at most `m + 1` can be removed by a change of generators (`normal_form`). For
`m = 2`, that is index `3`, every algebra of maximal dimension is therefore graded
(`index_three_is_graded`).

The step is `remove_degree`: a term `ψ` of degree `n` is cancelled by `x_i ↦ x_i - y_i`, where `y_i`
represents `ψ (x_i, ·) / n` for the top part of the form.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

variable {m : ℕ} {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K}

/-! ### Removing the low degrees -/

/-- One step: the terms of degree `n ≤ m + 1` are removed, without touching those above. -/
lemma remove_degree [CharZero K] (h : IsTopForm m Φ) (hn : MidNondeg m Φ) (hd : 2 ≤ d)
    (hm : 2 ≤ m) {n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m + 1) :
    ∃ θ : F K d →ₗ⁅K⁆ F K d, (∀ a, ∀ u ∈ deg K d a, θ u - u ∈ ge K d (a + 1)) ∧
      (∀ a b, n < a + b → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ (θ u) (θ v) = Φ u v) ∧
      (∀ a b, a + b = n → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ (θ u) (θ v) = 0) := by
  set s := 2 * m - n with hs
  have hs1 : 1 ≤ s := by omega
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy : ∀ i : Fin d, ∃ y ∈ deg K d (1 + s),
      ∀ w ∈ deg K d (n - 1), Φ y w = (n : K)⁻¹ * Φ (x i) w := by
    intro i
    obtain ⟨y, hy, e⟩ := top_pair_surj h.toIsInv hn hd (j := n - 1) (by omega) (by omega)
      ((n : K)⁻¹ • (Φ (x i)).domRestrict (deg K d (n - 1)))
    refine ⟨y, by rwa [show 1 + s = 2 * m - (n - 1) by omega], fun w hw => ?_⟩
    exact e ⟨w, hw⟩
  choose y ymem yval using hy
  let θ : F K d →ₗ⁅K⁆ F K d := FreeLieAlgebra.lift K fun i => x i - y i
  have θx : ∀ i, θ (x i) = x i - y i := fun i => FreeLieAlgebra.lift_of_apply _ _
  let P : ℕ → F K d → Prop := fun a u =>
    ∃ e ∈ deg K d (a + s), ∃ f ∈ ge K d (a + s + 1), θ u = u - e + f ∧
      ∀ b w, a + b = n → w ∈ deg K d b → Φ e w = (a : K) * (n : K)⁻¹ * Φ u w
  have words : ∀ l : List (Fin d), l ≠ [] → P l.length (word l) := by
    refine pos_induction (P := P) (fun i => ?_) ?_
    · refine ⟨y i, ymem i, 0, zero_mem _, by rw [θx, add_zero], fun b w hb hw => ?_⟩
      rw [Nat.cast_one, one_mul]
      exact yval i w (by rwa [show n - 1 = b by omega])
    · rintro i a u ha hu ⟨e, he, f, hf, eq, val⟩
      have hxi : x i ∈ ge K d 1 := mem_ge le_rfl (x_mem i)
      have hyi : y i ∈ ge K d (1 + s) := mem_ge le_rfl (ymem i)
      have heg : e ∈ ge K d (a + s) := mem_ge le_rfl he
      refine ⟨⁅y i, u⁆ + ⁅x i, e⁆, add_mem ?_ ?_,
        ⁅x i, f⁆ + ⁅y i, e⁆ - ⁅y i, f⁆, sub_mem (add_mem ?_ ?_) ?_, ?_, ?_⟩
      · rw [show a + 1 + s = 1 + s + a by omega]
        exact lie_mem (ymem i) hu
      · rw [show a + 1 + s = a + s + 1 by omega]
        exact lie_x_mem i he
      · exact ge_anti (by omega) (lie_ge hxi hf)
      · exact ge_anti (by omega) (lie_ge hyi heg)
      · exact ge_anti (by omega) (lie_ge hyi hf)
      · rw [LieHom.map_lie, θx, eq]
        simp only [sub_lie, lie_add, lie_sub]
        abel
      · intro b w hb hw
        have hxw : ⁅x i, w⁆ ∈ deg K d (b + 1) := lie_x_mem i hw
        have e1 : Φ ⁅y i, u⁆ w = (n : K)⁻¹ * Φ ⁅x i, u⁆ w := by
          rw [h.invariant, h.invariant]
          refine yval i _ ?_
          rw [show n - 1 = a + b by omega]
          exact lie_mem hu hw
        have e2 : Φ ⁅x i, e⁆ w = (a : K) * (n : K)⁻¹ * Φ ⁅x i, u⁆ w := by
          rw [← lie_skew (x i) e, ← lie_skew (x i) u]
          simp only [map_neg, LinearMap.neg_apply]
          rw [h.invariant, h.invariant, val (b + 1) _ (by omega) hxw, mul_neg]
        rw [map_add, LinearMap.add_apply, e1, e2]
        push_cast
        ring
  have main : ∀ a, ∀ u ∈ deg K d a, P a u := by
    intro a u hu
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [deg_zero, Submodule.mem_bot] at hu
      exact ⟨0, zero_mem _, 0, zero_mem _, by simp [hu], by simp [hu]⟩
    refine deg_induction (P := P a) (fun l hl => ?_)
      ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp⟩ ?_ ?_ hu
    · have : l ≠ [] := by rintro rfl; simp at hl; omega
      exact hl ▸ words l this
    · rintro p q ⟨e, he, f, hf, eq, val⟩ ⟨e', he', f', hf', eq', val'⟩
      refine ⟨e + e', add_mem he he', f + f', add_mem hf hf', ?_, fun b w hb hw => ?_⟩
      · rw [map_add, eq, eq']; abel
      · simp only [map_add, LinearMap.add_apply, val b w hb hw, val' b w hb hw, mul_add]
    · rintro c p ⟨e, he, f, hf, eq, val⟩
      refine ⟨c • e, Submodule.smul_mem _ c he, c • f, Submodule.smul_mem _ c hf, ?_,
        fun b w hb hw => ?_⟩
      · rw [map_smul, eq, smul_add, smul_sub]
      · simp only [map_smul, LinearMap.smul_apply, val b w hb hw, smul_eq_mul]
        ring
  have expand : ∀ a b, n ≤ a + b → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b,
      ∀ e ∈ deg K d (a + s), ∀ f ∈ ge K d (a + s + 1), ∀ e' ∈ deg K d (b + s),
      ∀ f' ∈ ge K d (b + s + 1),
      Φ (u - e + f) (v - e' + f') = Φ u v - Φ u e' - Φ e v := by
    intro a b hab u hu v hv e he f hf e' he' f' hf'
    have gu : u ∈ ge K d a := mem_ge le_rfl hu
    have gv : v ∈ ge K d b := mem_ge le_rfl hv
    have ge1 : e ∈ ge K d (a + s) := mem_ge le_rfl he
    have ge2 : e' ∈ ge K d (b + s) := mem_ge le_rfl he'
    have z1 := h.eq_zero_ge (by omega) gu hf'
    have z2 := h.eq_zero_ge (by omega) ge1 ge2
    have z3 := h.eq_zero_ge (by omega) ge1 hf'
    have z4 := h.eq_zero_ge (by omega) hf gv
    have z5 := h.eq_zero_ge (by omega) hf ge2
    have z6 := h.eq_zero_ge (by omega) hf hf'
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z1, z2, z3, z4, z5, z6]
    ring
  refine ⟨θ, fun a u hu => ?_, fun a b hab u hu v hv => ?_, fun a b hab u hu v hv => ?_⟩
  · obtain ⟨e, he, f, hf, eq, -⟩ := main a u hu
    rw [eq, show u - e + f - u = f - e by abel]
    exact sub_mem (ge_anti (by omega) hf) (mem_ge (by omega) he)
  · obtain ⟨e, he, f, hf, eq, -⟩ := main a u hu
    obtain ⟨e', he', f', hf', eq', -⟩ := main b v hv
    rw [eq, eq', expand a b (by omega) u hu v hv e he f hf e' he' f' hf',
      h.bounded hu he' (by omega), h.bounded he hv (by omega), sub_zero, sub_zero]
  · obtain ⟨e, he, f, hf, eq, val⟩ := main a u hu
    obtain ⟨e', he', f', hf', eq', val'⟩ := main b v hv
    rw [eq, eq', expand a b (by omega) u hu v hv e he f hf e' he' f' hf', h.symm u e',
      val' a u (by omega) hu, val b v hab hv, h.symm v u]
    have : (a : K) + b = n := by exact_mod_cast hab
    field_simp
    linear_combination (-(Φ u v)) * this

/-- **Normal form.** Every algebra of maximal dimension is isometric to one whose form has no terms
of degree `≤ m + 1`, which agrees with the given one above degree `m + 1`. -/
theorem normal_form [CharZero K] (h : IsTopForm m Φ) (hn : MidNondeg m Φ) (hd : 2 ≤ d)
    (hm : 2 ≤ m) :
    ∃ (Φ' : F K d →ₗ[K] F K d →ₗ[K] K) (h' : IsTopForm m Φ'), MidNondeg m Φ' ∧
      Isometric h'.toIsInv h.toIsInv ∧
      (∀ a b, m + 1 < a + b → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = Φ u v) ∧
      (∀ a b, a + b ≤ m + 1 → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = 0) := by
  have step : ∀ j, j ≤ m →
      ∃ (Φ' : F K d →ₗ[K] F K d →ₗ[K] K) (h' : IsTopForm m Φ'), MidNondeg m Φ' ∧
        Isometric h'.toIsInv h.toIsInv ∧
        (∀ a b, m + 1 < a + b → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = Φ u v) ∧
        (∀ a b, m + 1 - j < a + b → a + b ≤ m + 1 →
          ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Φ, h, hn, Isometric.refl _, fun _ _ _ _ _ _ _ => rfl, fun a b h1 h2 => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨Φ1, h1, n1, iso, top, zero⟩ := ih (by omega)
      obtain ⟨θ, high, above, at_⟩ :=
        remove_degree h1 n1 hd hm (n := m + 1 - j) (by omega) (by omega)
      have h2 : IsTopForm m (pullL θ Φ1) :=
        { h1.toIsInv.pullL θ with
          bounded := fun {a b u v} hu hv hab => by
            change Φ1 (θ u) (θ v) = 0
            rw [above a b (by omega) u hu v hv, h1.bounded hu hv hab] }
      refine ⟨pullL θ Φ1, h2, ?_, ?_, ?_, ?_⟩
      · intro u hu h0
        refine n1 u hu fun v hv => ?_
        rw [← above m m (by omega) u hu v hv]
        exact h0 v hv
      · exact (isometric_pullL h1.toIsInv θ (surj_mod_radical h1 θ high)).trans iso
      · intro a b hab u hu v hv
        change Φ1 (θ u) (θ v) = Φ u v
        rw [above a b (by omega) u hu v hv, top a b hab u hu v hv]
      · intro a b hlt hle u hu v hv
        change Φ1 (θ u) (θ v) = 0
        rcases eq_or_ne (a + b) (m + 1 - j) with e | e
        · exact at_ a b e u hu v hv
        · rw [above a b (by omega) u hu v hv]
          exact zero a b (by omega) hle u hu v hv
  obtain ⟨Φ', h', n', iso, top, zero⟩ := step m le_rfl
  refine ⟨Φ', h', n', iso, top, fun a b hab u hu v hv => ?_⟩
  by_cases h1 : 1 < a + b
  · exact zero a b (by omega) hab u hu v hv
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  · obtain rfl : b = 0 := by omega
    rw [deg_zero, Submodule.mem_bot] at hv
    simp [hv]

/-- **Index 3.** For `m = 2` the normal form is graded. -/
theorem graded_of_index_three [CharZero K] (h : IsTopForm 2 Φ) (hn : MidNondeg 2 Φ) (hd : 2 ≤ d) :
    ∃ (Ψ : F K d →ₗ[K] F K d →ₗ[K] K) (hΨ : IsDegForm 2 Ψ), MidNondeg 2 Ψ ∧
      Isometric hΨ.isInv h.toIsInv := by
  obtain ⟨Ψ, h', n', iso, -, zero⟩ := normal_form h hn hd le_rfl
  have hΨ : IsDegForm 2 Ψ :=
    { symm := h'.symm
      invariant := h'.invariant
      degree := fun {a b u v} hu hv hab => by
        rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
        · exact zero a b (by omega) u hu v hv
        · exact h'.bounded hu hv hgt }
  exact ⟨Ψ, hΨ, n', iso⟩

/-- **Every** quadratic algebra of index `3` and maximal dimension is graded. -/
theorem index_three_is_graded [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B)
    (π : F K d →ₗ⁅K⁆ L) (hπ : Function.Surjective π) (hd : 2 ≤ d)
    (h : lowerCentralSeries K L L 3 = ⊥)
    (hfin : finrank K L = ∑ i ∈ Finset.Icc 1 1, finrank K (deg K d i) +
      ∑ i ∈ Finset.Icc 1 2, finrank K (deg K d i)) :
    ∃ (Ψ : F K d →ₗ[K] F K d →ₗ[K] K) (hΨ : IsDegForm 2 Ψ), MidNondeg 2 Ψ ∧
      ∃ f : Q hΨ.isInv ≃ₗ⁅K⁆ L, ∀ a b, B (f a) (f b) = qform hΨ.isInv a b := by
  obtain ⟨Φ, hΦ, nd, f, hf⟩ := exists_topForm (m := 2) hB π hπ hd (by omega) h hfin
  obtain ⟨Ψ, hΨ, n', g, hg⟩ := graded_of_index_three hΦ nd hd
  exact ⟨Ψ, hΨ, n', g.trans f, fun a b => (hf _ _).trans (hg a b)⟩

end MaximalQuadratic

end
