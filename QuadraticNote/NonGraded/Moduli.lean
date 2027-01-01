import QuadraticNote.NonGraded.Thirteen

/-!
# Dimension 13: classifying the algebras which are not graded

Let `d = 2`, `t = 7`, and let `T` be a graded form, of degree `8`. After the normal form theorem
every algebra with middle form `T` is `T + ψ`, where `ψ` is a form of degree `6`.

* `isometric_add_iff`: `T + ψ'` and `T + ψ` are isometric iff some `g ∈ GL₂` preserving `T` and
  some derivation `D` raising degrees by `2` satisfy `g^* ψ' = ψ + T(D ·, ·) + T(·, D ·)`.
* Suppose the kernel of `2 G + τ q0` is a line `K n` with `n` non isotropic, and let
  `kappa n ψ` be the pairing of `n` with the values of `ψ` on the degree `3`. Then `kappa n ψ ^ 4`
  is a **complete invariant**: `isometric_add_iff_kappa`. Every value is taken
  (`exists_kappa_eq`), so these algebras are parametrised by the field.
* `infinitely_many_thirteen`: there are infinitely many pairwise non isometric algebras of
  dimension `13` with the same middle form.
-/

open LieModule Module Matrix

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-! ### Generalities on forms -/

lemma Isometric.symm {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} {h1 : IsInv Φ} {h2 : IsInv Ψ}
    (a : Isometric h1 h2) : Isometric h2 h1 := by
  obtain ⟨f, hf⟩ := a
  refine ⟨f.symm, fun a b => ?_⟩
  have := hf (f.symm a) (f.symm b)
  rw [f.apply_symm_apply, f.apply_symm_apply] at this
  exact this.symm

lemma Isometric.of_eq_left {Φ Ψ χ : F K d →ₗ[K] F K d →ₗ[K] K} {h1 : IsInv Φ} {h2 : IsInv Ψ}
    (a : Isometric h1 h2) (e : Φ = χ) (h3 : IsInv χ) : Isometric h3 h2 := by
  subst e
  exact a

/-- Forms which agree on all homogeneous pairs are equal. -/
lemma form_ext_deg {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K}
    (h : ∀ a b, ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ u v = Ψ u v) : Φ = Ψ := by
  have top : ∀ w : F K d, w ∈ ⨆ a, deg K d a := fun w => by
    rw [iSup_deg]
    exact Submodule.mem_top
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  refine Submodule.iSup_induction (deg K d) (motive := fun u => Φ u v = Ψ u v) (top u)
    (fun a u hu => ?_) (by simp) (fun p q hp hq => by simp [hp, hq])
  refine Submodule.iSup_induction (deg K d) (motive := fun v => Φ u v = Ψ u v) (top v)
    (fun b v hv => h a b u hu v hv) (by simp) (fun p q hp hq => by simp [hp, hq])

/-- A linear substitution preserves graded forms. -/
lemma IsDegForm.pullL {Φ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsDegForm m Φ)
    (g : (Fin d → K) →ₗ[K] (Fin d → K)) : IsDegForm m (pullL (lin g) Φ) where
  symm := (h.isInv.pullL (lin g)).symm
  invariant := (h.isInv.pullL (lin g)).invariant
  degree hu hv hab := h.degree (lin_mem g hu) (lin_mem g hv) hab

lemma IsDegForm.add {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsDegForm m Φ) (h' : IsDegForm m Ψ) :
    IsDegForm m (Φ + Ψ) where
  symm u v := congrArg₂ (· + ·) (h.symm u v) (h'.symm u v)
  invariant u v w := congrArg₂ (· + ·) (h.invariant u v w) (h'.invariant u v w)
  degree hu hv hab := by
    change Φ _ _ + Ψ _ _ = 0
    rw [h.degree hu hv hab, h'.degree hu hv hab, add_zero]

lemma IsDegForm.sub {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsDegForm m Φ) (h' : IsDegForm m Ψ) :
    IsDegForm m (Φ - Ψ) where
  symm u v := congrArg₂ (· - ·) (h.symm u v) (h'.symm u v)
  invariant u v w := congrArg₂ (· - ·) (h.invariant u v w) (h'.invariant u v w)
  degree hu hv hab := by
    change Φ _ _ - Ψ _ _ = 0
    rw [h.degree hu hv hab, h'.degree hu hv hab, sub_zero]

/-- The symmetric part of `T(D ·, ·)`, for `D` raising degrees by `2`, is graded of degree `6`. -/
lemma isDegForm_delta {T : F K d →ₗ[K] F K d →ₗ[K] K} (hT : IsDegForm 4 T)
    {D : LieDerivation K (F K d) (F K d)} (hD : ∀ i, D (x i) ∈ deg K d (1 + 2)) :
    IsDegForm 3 (T.comp (D : F K d →ₗ[K] F K d) + T.compl₂ (D : F K d →ₗ[K] F K d)) where
  symm p q := by
    change T (D p) q + T p (D q) = T (D q) p + T q (D p)
    rw [hT.symm (D p) q, hT.symm p (D q), add_comm]
  invariant p q r := by
    change T (D ⁅p, q⁆) r + T ⁅p, q⁆ (D r) = T (D p) ⁅q, r⁆ + T p (D ⁅q, r⁆)
    rw [LieDerivation.apply_lie_eq_add, LieDerivation.apply_lie_eq_add]
    simp only [map_add, LinearMap.add_apply, hT.invariant]
    abel
  degree {a b p q} hp hq hab := by
    change T (D p) q + T p (D q) = 0
    rw [hT.degree (derivation_degree hD hp) hq (by omega),
      hT.degree hp (derivation_degree hD hq) (by omega), add_zero]

/-! ### When are two algebras over `T` isometric? -/

variable {T ψ ψ' : F K 2 →ₗ[K] F K 2 →ₗ[K] K}

/-- Necessity: an isometry gives a linear substitution preserving `T` and a derivation. -/
lemma of_isometric_add [CharZero K] (hT : IsDegForm 4 T) (hn : MidNondeg 4 T)
    (hψ : IsDegForm 3 ψ) (hψ' : IsDegForm 3 ψ')
    (iso : Isometric (isTopForm_add_six hT hψ').toIsInv (isTopForm_add_six hT hψ).toIsInv) :
    ∃ (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (D : LieDerivation K (F K 2) (F K 2)),
      (∀ i, D (x i) ∈ deg K 2 (1 + 2)) ∧ pullL (lin g.toLinearMap) T = T ∧
      ∀ a b, a + b = 6 → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b,
        ψ' (lin g.toLinearMap u) (lin g.toLinearMap v) = ψ u v + (T (D u) v + T u (D v)) := by
  have top := isTopForm_add_six hT hψ
  obtain ⟨Θ, e, forms, Θvec⟩ := exists_lift_isometry (le_refl 2) (by omega) top
    (midNondeg_add_six hn hψ) (isTopForm_add_six hT hψ').toIsInv iso
  -- make the linear part the identity
  set g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := e.symm with hg
  set Θ1 := Θ.comp (lin g.toLinearMap) with hΘ1
  have Θ1x : ∀ i, Θ1 (x i) - x i ∈ ge K 2 2 := by
    intro i
    have := Θvec (g (Pi.single i 1))
    rw [show e (g (Pi.single i 1)) = Pi.single i 1 from e.apply_symm_apply _, vec_single] at this
    change Θ (lin g.toLinearMap (x i)) - x i ∈ ge K 2 2
    rw [lin_x]
    exact this
  set T' := pullL (lin g.toLinearMap) T with hT'
  set ψ'' := pullL (lin g.toLinearMap) ψ' with hψ''
  have hT'd : IsDegForm 4 T' := hT.pullL _
  have hψ''d : IsDegForm 3 ψ'' := hψ'.pullL _
  have forms1 : ∀ u v, (T + ψ) (Θ1 u) (Θ1 v) = (T' + ψ'') u v := fun u v => forms _ _
  obtain ⟨h, E, D, h1, Ex, Dmem, Θ'x⟩ := exists_exp_normalisation Θ1x
  -- the top degree: `g` preserves `T`
  have same : T' = T := by
    refine eq_of_middle hT'd hT fun u hu v hv => ?_
    have a1 : (T' + ψ'') u v = T' u v := by
      rw [LinearMap.add_apply, LinearMap.add_apply, hψ''d.degree hu hv (by omega), add_zero]
    have high : ∀ w ∈ deg K 2 4, Θ1 w - w ∈ ge K 2 5 := fun w hw => sub_self_mem_ge Θ1x hw
    have gu : u ∈ ge K 2 4 := mem_ge le_rfl hu
    have gv : v ∈ ge K 2 4 := mem_ge le_rfl hv
    have expand : ∀ P : F K 2 →ₗ[K] F K 2 →ₗ[K] K, P u (Θ1 v - v) = 0 → P (Θ1 u - u) v = 0 →
        P (Θ1 u - u) (Θ1 v - v) = 0 → P (Θ1 u) (Θ1 v) = P u v := by
      intro P z1 z2 z3
      have e1 : Θ1 u = u + (Θ1 u - u) := by abel
      have e2 : Θ1 v = v + (Θ1 v - v) := by abel
      rw [e1, e2]
      simp only [map_add, LinearMap.add_apply, z1, z2, z3, add_zero]
    have a2 : (T + ψ) (Θ1 u) (Θ1 v) = (T + ψ) u v :=
      expand _ (top.eq_zero_ge (by omega) gu (high v hv))
        (top.eq_zero_ge (by omega) (high u hu) gv)
        (top.eq_zero_ge (by omega) (high u hu) (high v hv))
    rw [← a1, ← forms1, a2, LinearMap.add_apply, LinearMap.add_apply,
      hψ.degree hu hv (by omega), add_zero]
  refine ⟨g, D, Dmem, same, fun a b hab u hu v hv => ?_⟩
  have lhs : (T + ψ) ((Θ1.comp E) u) ((Θ1.comp E) v) = ψ u v + (T (D u) v + T u (D v)) := by
    rw [top_apply_derivation top (by omega : 1 ≤ 2) Dmem Θ'x (by omega) hu hv]
    have Du := derivation_degree Dmem hu
    have Dv := derivation_degree Dmem hv
    simp only [LinearMap.add_apply]
    rw [hT.degree hu hv (by omega), hψ.degree Du hv (by omega), hψ.degree hu Dv (by omega)]
    ring
  have rhs : (T + ψ) ((Θ1.comp E) u) ((Θ1.comp E) v) = ψ'' u v := by
    change (T + ψ) (Θ1 (E u)) (Θ1 (E v)) = ψ'' u v
    rw [forms1, same]
    exact exp_degree_six hT hψ''d h1 Ex hab hu hv
  rw [← lhs, rhs]
  rfl

/-- Sufficiency: substitute `xᵢ ↦ xᵢ + D xᵢ` and take the normal form. -/
lemma isometric_add_of [CharZero K] (hT : IsDegForm 4 T) (hn : MidNondeg 4 T)
    (hψ : IsDegForm 3 ψ) (hψ' : IsDegForm 3 ψ') (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    (D : LieDerivation K (F K 2) (F K 2)) (Dmem : ∀ i, D (x i) ∈ deg K 2 (1 + 2))
    (same : pullL (lin g.toLinearMap) T = T)
    (six : ∀ a b, a + b = 6 → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b,
      ψ' (lin g.toLinearMap u) (lin g.toLinearMap v) = ψ u v + (T (D u) v + T u (D v))) :
    Isometric (isTopForm_add_six hT hψ').toIsInv (isTopForm_add_six hT hψ).toIsInv := by
  have top := isTopForm_add_six hT hψ
  set ψ'' := pullL (lin g.toLinearMap) ψ' with hψ''
  have hψ''d : IsDegForm 3 ψ'' := hψ'.pullL _
  -- the linear substitution
  have step1 : Isometric (isTopForm_add_six hT hψ''d).toIsInv
      (isTopForm_add_six hT hψ').toIsInv := by
    have e : pullL (lin g.toLinearMap) (T + ψ') = T + ψ'' := by
      refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
      change T (lin g.toLinearMap u) (lin g.toLinearMap v) + ψ' _ _ = T u v + ψ'' u v
      rw [show T (lin g.toLinearMap u) (lin g.toLinearMap v) = T u v from
        LinearMap.congr_fun (LinearMap.congr_fun same u) v]
      rfl
    have sur : ∀ u, ∃ v, (T + ψ') u = (T + ψ') (lin g.toLinearMap v) := fun u =>
      ⟨lin g.symm.toLinearMap u, by
        rw [lin_lin (g := g.toLinearMap) (g' := g.symm.toLinearMap) g.apply_symm_apply]⟩
    have := isometric_pullL (isTopForm_add_six hT hψ').toIsInv (lin g.toLinearMap) sur
    simp only [e] at this
    exact this
  -- the quadratic substitution
  let σ : F K 2 →ₗ⁅K⁆ F K 2 := FreeLieAlgebra.lift K fun i => x i + D (x i)
  have σx : ∀ i, σ (x i) = x i + D (x i) := fun i => FreeLieAlgebra.lift_of_apply _ _
  have σD : ∀ i, σ (x i) - x i - D (x i) ∈ ge K 2 (2 + 2) := fun i => by
    rw [σx, show x i + D (x i) - x i - D (x i) = 0 by abel]
    exact zero_mem _
  have σup : ∀ a, ∀ u ∈ deg K 2 a, σ u - u ∈ ge K 2 (a + 1) := by
    intro a u hu
    have h1 := approx_derivation (by omega : 1 ≤ 2) Dmem σD hu
    have h2 : D u ∈ ge K 2 (a + 1) :=
      mem_ge (by omega) (derivation_degree Dmem hu)
    have := add_mem (ge_anti (show a + 1 ≤ a + 2 + 1 by omega) h1) h2
    rwa [sub_add_cancel] at this
  have effect : ∀ a b, 6 ≤ a + b → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b,
      pullL σ (T + ψ) u v = (T + ψ) u v + (T (D u) v + T u (D v)) := by
    intro a b hab u hu v hv
    change (T + ψ) (σ u) (σ v) = _
    rw [top_apply_derivation top (by omega : 1 ≤ 2) Dmem σD (by omega) hu hv]
    have Du := derivation_degree Dmem hu
    have Dv := derivation_degree Dmem hv
    simp only [LinearMap.add_apply]
    rw [hψ.degree Du hv (by omega), hψ.degree hu Dv (by omega), add_zero, add_zero]
  have above : ∀ a b, 6 < a + b → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b,
      pullL σ (T + ψ) u v = (T + ψ) u v := by
    intro a b hab u hu v hv
    rw [effect a b (by omega) u hu v hv,
      hT.degree (derivation_degree Dmem hu) hv (by omega),
      hT.degree hu (derivation_degree Dmem hv) (by omega), add_zero, add_zero]
  have hP : IsTopForm 4 (pullL σ (T + ψ)) :=
    { top.toIsInv.pullL σ with
      bounded := fun {a b u v} hu hv hab => by
        rw [above a b (by omega) u hu v hv, top.bounded hu hv hab] }
  have nP : MidNondeg 4 (pullL σ (T + ψ)) := by
    intro u hu h0
    refine midNondeg_add_six hn hψ u hu fun v hv => ?_
    rw [← above 4 4 (by omega) u hu v hv]
    exact h0 v hv
  obtain ⟨Φ', h', _, iso, keep, low⟩ := normal_form hP nP le_rfl (by omega)
  have eΦ : Φ' = T + ψ'' := by
    refine form_ext_deg fun a b u hu v hv => ?_
    rcases Nat.lt_or_ge 5 (a + b) with h6 | h5
    · rw [keep a b (by omega) u hu v hv]
      rcases eq_or_ne (a + b) 6 with e6 | e6
      · rw [effect a b (by omega) u hu v hv, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.add_apply, LinearMap.add_apply,
          show ψ'' u v = ψ u v + (T (D u) v + T u (D v)) from six a b e6 u hu v hv, add_assoc]
      · rw [above a b (by omega) u hu v hv, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.add_apply, LinearMap.add_apply, hψ.degree hu hv (by omega),
          hψ''d.degree hu hv (by omega)]
    · rw [low a b (by omega) u hu v hv, LinearMap.add_apply, LinearMap.add_apply,
        hT.degree hu hv (by omega), hψ''d.degree hu hv (by omega), add_zero]
  subst eΦ
  exact step1.symm.trans (iso.trans (isometric_pullL top.toIsInv σ (surj_mod_radical top σ σup)))

/-- **Isometry of the algebras over `T`.** -/
theorem isometric_add_iff [CharZero K] (hT : IsDegForm 4 T) (hn : MidNondeg 4 T)
    (hψ : IsDegForm 3 ψ) (hψ' : IsDegForm 3 ψ') :
    Isometric (isTopForm_add_six hT hψ').toIsInv (isTopForm_add_six hT hψ).toIsInv ↔
      ∃ (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (D : LieDerivation K (F K 2) (F K 2)),
        (∀ i, D (x i) ∈ deg K 2 (1 + 2)) ∧ pullL (lin g.toLinearMap) T = T ∧
        ∀ a b, a + b = 6 → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b,
          ψ' (lin g.toLinearMap u) (lin g.toLinearMap v) = ψ u v + (T (D u) v + T u (D v)) :=
  ⟨of_isometric_add hT hn hψ hψ', fun ⟨g, D, Dm, same, six⟩ =>
    isometric_add_of hT hn hψ hψ' g D Dm same six⟩

/-- Every algebra with middle form `T` is one of the `T + ψ`. -/
theorem exists_isometric_add [CharZero K] {Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K}
    (h : IsTopForm 4 Φ) (hn : MidNondeg 4 Φ) (hT : IsDegForm 4 T)
    (mid : ∀ u ∈ deg K 2 4, ∀ v ∈ deg K 2 4, Φ u v = T u v) :
    ∃ (ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hψ : IsDegForm 3 ψ),
      Isometric (isTopForm_add_six hT hψ).toIsInv h.toIsInv := by
  obtain ⟨Φ', h', _, iso, keep, low⟩ := normal_form h hn le_rfl (by omega)
  have quad : IsQuadratic (qform h'.toIsInv) :=
    { symm := fun a b => by
        obtain ⟨u, rfl⟩ := qmk_surjective h'.toIsInv a
        obtain ⟨v, rfl⟩ := qmk_surjective h'.toIsInv b
        exact h'.symm u v
      invariant := fun a b c => by
        obtain ⟨u, rfl⟩ := qmk_surjective h'.toIsInv a
        obtain ⟨v, rfl⟩ := qmk_surjective h'.toIsInv b
        obtain ⟨w, rfl⟩ := qmk_surjective h'.toIsInv c
        exact h'.invariant u v w
      nondegenerate := fun a ha => by
        obtain ⟨u, rfl⟩ := qmk_surjective h'.toIsInv a
        exact (qmk_eq_zero h'.toIsInv u).2 (LinearMap.ext fun v => ha (qmk h'.toIsInv v)) }
  set L := leading 4 (qform h'.toIsInv) (qmk h'.toIsInv) with hL
  set ψ := leading 3 (qform h'.toIsInv) (qmk h'.toIsInv) with hψdef
  have hψ : IsDegForm 3 ψ := isDegForm_leading _ _ quad
  have Leq : L = T := by
    refine eq_of_middle (isDegForm_leading _ _ quad) hT fun u hu v hv => ?_
    rw [hL, leading_of_mem _ _ hu hv, ite_eq_left (by omega)]
    change Φ' u v = T u v
    rw [keep 4 4 (by omega) u hu v hv, mid u hu v hv]
  have eΦ : Φ' = T + ψ := by
    refine form_ext_deg fun a b u hu v hv => ?_
    have lT : T u v = if a + b = 8 then Φ' u v else 0 := by
      rw [← Leq, hL, leading_of_mem _ _ hu hv]
      split_ifs <;> rfl
    have lψ : ψ u v = if a + b = 6 then Φ' u v else 0 := by
      rw [hψdef, leading_of_mem _ _ hu hv]
      split_ifs <;> rfl
    rw [LinearMap.add_apply, LinearMap.add_apply, lT, lψ]
    rcases eq_or_ne (a + b) 8 with e8 | e8
    · simp [e8]
    rcases eq_or_ne (a + b) 6 with e6 | e6
    · simp [e6]
    rw [ite_eq_right e8, ite_eq_right e6, add_zero]
    rcases eq_or_ne (a + b) 7 with e7 | e7
    · exact degree_seven_eq_zero h'.toIsInv e7 hu hv
    rcases Nat.lt_or_ge 8 (a + b) with hgt | hle
    · exact h'.bounded hu hv (by omega)
    · exact low a b (by omega) u hu v hv
  exact ⟨ψ, hψ, iso.of_eq_left eΦ _⟩

/-! ### The invariant -/

/-- The values of a form on the basis `u₀, u₁` of the degree `3`. -/
def vals (ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) : Fin 3 → K :=
  ![ψ (u3 K 0) (u3 K 0), ψ (u3 K 0) (u3 K 1), ψ (u3 K 1) (u3 K 1)]

/-- The pairing of `n` with these values. -/
def kappa (n : Fin 3 → K) (ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) : K := n ⬝ᵥ vals ψ

/-- A form of degree `6` is determined by its values on `u₀, u₁`. -/
lemma eq_of_vals (hψ : IsDegForm 3 ψ) (hψ' : IsDegForm 3 ψ') (h : vals ψ = vals ψ') :
    ψ = ψ' := by
  have basis : ∀ i j : Fin 2, ψ (u3 K i) (u3 K j) = ψ' (u3 K i) (u3 K j) := by
    have e00 := congrFun h 0
    have e01 := congrFun h 1
    have e11 := congrFun h 2
    simp only [vals, cons_val_zero, cons_val_one, cons_val] at e00 e01 e11
    intro i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · change ψ (u3 K 1) (u3 K 0) = ψ' (u3 K 1) (u3 K 0)
      rw [hψ.symm, hψ'.symm]
      exact e01
    · exact e11
  refine eq_of_middle hψ hψ' fun p hp q hq => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (deg_three_le hp)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (deg_three_le hq)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, basis]

/-- The action of `G` on the basis words of degree `4`. -/
def R4 (G : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K := G.det • sym2 G

lemma lin_w4 (G : Matrix (Fin 2) (Fin 2) K) (i : Fin 3) :
    lin (Matrix.toLin' G) (w4 K i) = ∑ j, R4 G j i • w4 K j := lin24 G i

lemma lin_u3 (G : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    lin (Matrix.toLin' G) (u3 K i) = G.det • ∑ j, G j i • u3 K j := by
  have lx : ∀ k : Fin 2, lin (Matrix.toLin' G) (x k) = G 0 k • x 0 + G 1 k • x 1 := by
    intro k
    rw [lin_x, vec_apply, Fin.sum_univ_two]
    simp
  have lz : lin (Matrix.toLin' G) (z2 K) = G.det • z2 K := by
    have s10 : ⁅(x 1 : F K 2), (x 0 : F K 2)⁆ = -z2 K := (lie_skew _ _).symm
    have s01 : ⁅(x 0 : F K 2), (x 1 : F K 2)⁆ = z2 K := rfl
    rw [← s01, LieHom.map_lie, lx, lx, s01, Matrix.det_fin_two]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, s10, s01, smul_zero]
    module
  have hu : ∀ k, u3 K k = ⁅x k, z2 K⁆ := fun _ => rfl
  rw [Fin.sum_univ_two, hu, LieHom.map_lie, lx, lz, hu, hu]
  simp only [add_lie, smul_lie, lie_smul]

/-- The action of `G` on `kappa` is through its action on `n`. -/
lemma kappa_pull (hψ : IsDegForm 3 ψ) (G : Matrix (Fin 2) (Fin 2) K) (n : Fin 3 → K) :
    kappa n (pullL (lin (Matrix.toLin' G)) ψ) = G.det * kappa (R4 G *ᵥ n) ψ := by
  have s10 : ψ (u3 K 1) (u3 K 0) = ψ (u3 K 0) (u3 K 1) := hψ.symm _ _
  have v : ∀ i j : Fin 2, pullL (lin (Matrix.toLin' G)) ψ (u3 K i) (u3 K j) =
      G.det ^ 2 * ∑ k, ∑ l, G k i * G l j * ψ (u3 K k) (u3 K l) := by
    intro i j
    change ψ (lin (Matrix.toLin' G) (u3 K i)) (lin (Matrix.toLin' G) (u3 K j)) = _
    rw [lin_u3, lin_u3]
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  simp only [kappa, vals, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val, v]
  simp only [R4, sym2, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
    cons_val_fin_one, smul_eq_mul, s10]
  ring

/-- The matrix of the middle form is invertible. -/
lemma det_G4_ne_zero [CharZero K] (hT : IsDegForm 4 T) (hn : MidNondeg 4 T) : (G4 T).det ≠ 0 := by
  intro h0
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have li : LinearIndependent K (w4 K) := by
    obtain ⟨b, hb⟩ := (all_middle_forms_two_four (K := K)).1
    have e : (fun i => (deg K 2 4).subtype (b i)) = w4 K := funext hb
    rw [← e]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have mem : ∀ i, w4 K i ∈ deg K 2 4 := fun i => by
    have := word_mem (K := K) (w24 i)
    rwa [show (w24 i).length = 4 by fin_cases i <;> rfl] at this
  have span : deg K 2 4 ≤ Submodule.span K (Set.range (w4 K)) := by
    obtain ⟨b, hb⟩ := (all_middle_forms_two_four (K := K)).1
    intro w hw
    have e : w = ∑ i, b.repr ⟨w, hw⟩ i • w4 K i := by
      have := congrArg (deg K 2 4).subtype (b.sum_repr ⟨w, hw⟩)
      rw [map_sum] at this
      simp only [map_smul, Submodule.coe_subtype] at this
      rw [show w4 K = fun i => (b i : F K 2) from (funext hb).symm]
      exact this.symm
    rw [e]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have zero : ∑ i, v i • w4 K i = 0 := by
    refine hn _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem i)) fun w hw => ?_
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (span hw)
    have key : ∀ j, T (w4 K j) (∑ i, v i • w4 K i) = 0 := fun j => by
      have := congrFun hv j
      simp only [mulVec, dotProduct, G4, Matrix.of_apply, Pi.zero_apply] at this
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have flip : ∀ a b : F K 2, T a b = T b a := hT.symm
    generalize ∑ i, v i • w4 K i = V at key ⊢
    rw [flip, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, key, smul_zero]
  exact v0 (funext fun i => Fintype.linearIndependent_iff.1 li v zero i)

/-- A substitution preserving `T` preserves the matrix of its middle form, and `2 G + τ q0`. -/
lemma G4_pull (hT : IsDegForm 4 T) (G : Matrix (Fin 2) (Fin 2) K)
    (same : pullL (lin (Matrix.toLin' G)) T = T) :
    (R4 G)ᵀ * G4 T * R4 G = G4 T ∧ (R4 G)ᵀ * N4 T * R4 G = N4 T := by
  have GG : (R4 G)ᵀ * G4 T * R4 G = G4 T := by
    ext i j
    have e : T (lin (Matrix.toLin' G) (w4 K i)) (lin (Matrix.toLin' G) (w4 K j)) =
        T (w4 K i) (w4 K j) :=
      LinearMap.congr_fun (LinearMap.congr_fun same (w4 K i)) (w4 K j)
    rw [show G4 T i j = T (w4 K i) (w4 K j) from rfl, ← e, lin_w4, lin_w4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, G4, Matrix.of_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  refine ⟨GG, ?_⟩
  have qq : (R4 G)ᵀ * q0 * R4 G = G.det ^ 4 • q0 := by
    rw [R4, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      sym2_isometry, smul_smul, smul_smul]
    congr 1
    ring
  -- the trace is multiplied by `det ^ 4`
  have tr : G4 T 1 1 - G4 T 0 2 = G.det ^ 4 * (G4 T 1 1 - G4 T 0 2) := by
    have s10 : G4 T 1 0 = G4 T 0 1 := hT.symm _ _
    have s20 : G4 T 2 0 = G4 T 0 2 := hT.symm _ _
    have s21 : G4 T 2 1 = G4 T 1 2 := hT.symm _ _
    have e11 := congrFun (congrFun GG 1) 1
    have e02 := congrFun (congrFun GG 0) 2
    simp only [R4, sym2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
      cons_val_fin_one, smul_eq_mul, s10, s20, s21] at e11 e02
    rw [Matrix.det_fin_two] at e11 e02 ⊢
    linear_combination e02 - e11
  rw [N4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, GG,
    Matrix.mul_smul, Matrix.smul_mul, qq, smul_smul]
  congr 2
  rw [mul_comm]
  exact tr.symm

/-- A substitution preserving `T` multiplies `kappa` by a fourth root of unity. -/
lemma kappa_pow_four [CharZero K] (hT : IsDegForm 4 T) (hn : MidNondeg 4 T) (hψ : IsDegForm 3 ψ)
    {n : Fin 3 → K} (ker : ∀ v, N4 T *ᵥ v = 0 ↔ ∃ c : K, v = c • n)
    (aniso : n 1 ^ 2 - 4 * n 0 * n 2 ≠ 0) (G : Matrix (Fin 2) (Fin 2) K)
    (same : pullL (lin (Matrix.toLin' G)) T = T) :
    kappa n (pullL (lin (Matrix.toLin' G)) ψ) ^ 4 = kappa n ψ ^ 4 := by
  obtain ⟨GG, NN⟩ := G4_pull hT G same
  have dG := det_G4_ne_zero hT hn
  -- `det R = ± 1`
  have dR : (R4 G).det ^ 2 = 1 := by
    have := congrArg Matrix.det GG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    exact mul_right_cancel₀ dG (by rw [one_mul]; linear_combination this)
  have dRe : (R4 G).det = G.det ^ 6 := by
    rw [R4, Matrix.det_smul, det_sym2, Fintype.card_fin]
    ring
  have d12 : G.det ^ 12 = 1 := by
    rw [dRe] at dR
    linear_combination dR
  -- `R` preserves the kernel
  have Rn : N4 T *ᵥ (R4 G *ᵥ n) = 0 := by
    have n0 : N4 T *ᵥ n = 0 := (ker n).2 ⟨1, (one_smul _ _).symm⟩
    have u : IsUnit ((R4 G)ᵀ).det := by
      rw [Matrix.det_transpose]
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      rw [h0] at dR
      simp at dR
    have z : (R4 G)ᵀ *ᵥ (N4 T *ᵥ (R4 G *ᵥ n)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, NN, n0]
    exact eq_zero_of_mulVec_eq_zero u.ne_zero z
  obtain ⟨μ, hμ⟩ := (ker _).1 Rn
  -- `μ = ± det ^ 2`
  have μ2 : μ ^ 2 = G.det ^ 4 := by
    have disc : (R4 G *ᵥ n) 1 ^ 2 - 4 * (R4 G *ᵥ n) 0 * (R4 G *ᵥ n) 2 =
        G.det ^ 4 * (n 1 ^ 2 - 4 * n 0 * n 2) := by
      simp only [R4, sym2, mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
        Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one,
        smul_eq_mul]
      rw [Matrix.det_fin_two]
      ring
    rw [hμ] at disc
    simp only [Pi.smul_apply, smul_eq_mul] at disc
    exact mul_right_cancel₀ aniso (by linear_combination disc)
  have e : kappa n (pullL (lin (Matrix.toLin' G)) ψ) = G.det * μ * kappa n ψ := by
    rw [kappa_pull hψ, hμ, kappa, smul_dotProduct, smul_eq_mul, ← kappa, mul_assoc]
  rw [e, mul_pow, mul_pow, show μ ^ 4 = (μ ^ 2) ^ 2 by ring, μ2,
    show G.det ^ 4 * (G.det ^ 4) ^ 2 = G.det ^ 12 by ring, d12, one_mul]

/-- `kappa` does not see the derivations. -/
lemma kappa_delta [CharZero K] (hT : IsDegForm 4 T) {n : Fin 3 → K} (n0 : N4 T *ᵥ n = 0)
    {D : LieDerivation K (F K 2) (F K 2)} (Dmem : ∀ i, D (x i) ∈ deg K 2 (1 + 2)) :
    kappa n (T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2)) = 0 := by
  have coords : ∀ i, ∃ c : Fin 2 → K, D (x i) = c 0 • u3 K 0 + c 1 • u3 K 1 := by
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (deg_three_le (Dmem i))
    exact ⟨c, by rw [← hc, Fin.sum_univ_two]⟩
  obtain ⟨c, hc⟩ := coords 0
  obtain ⟨c', hc'⟩ := coords 1
  have part := symm_part hT.isInv D hc hc'
  have e : vals (T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2)) =
      -(N4 T *ᵥ ![c' 0, c' 1 - c 0, -c 1]) := by
    rw [← part]
    rfl
  have sym : (N4 T)ᵀ = N4 T := by
    have s : (G4 T)ᵀ = G4 T := by
      ext i j
      exact hT.symm _ _
    rw [N4, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, s, q0_transpose]
  rw [kappa, e, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose, sym, n0, zero_dotProduct,
    neg_zero]

/-- What is not seen by `kappa` is the symmetric part of a derivation. -/
lemma exists_delta_of_kappa [CharZero K] (hT : IsDegForm 4 T) {n : Fin 3 → K}
    (ker : ∀ v, N4 T *ᵥ v = 0 ↔ ∃ c : K, v = c • n) (nz : n ≠ 0) {χ : F K 2 →ₗ[K] F K 2 →ₗ[K] K}
    (hχ : IsDegForm 3 χ) (k0 : kappa n χ = 0) :
    ∃ D : LieDerivation K (F K 2) (F K 2), (∀ i, D (x i) ∈ deg K 2 (1 + 2)) ∧
      χ = T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2) := by
  have n0 : N4 T *ᵥ n = 0 := (ker n).2 ⟨1, (one_smul _ _).symm⟩
  have sym : (N4 T)ᵀ = N4 T := by
    have s : (G4 T)ᵀ = G4 T := by
      ext i j
      exact hT.symm _ _
    rw [N4, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, s, q0_transpose]
  -- the image of `2 G + τ q0` is the orthogonal of its kernel
  let f : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := (N4 T).mulVecLin
  let p : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun s => n ⬝ᵥ s
      map_add' := fun a b => dotProduct_add _ _ _
      map_smul' := fun c a => dotProduct_smul _ _ _ }
  have le : LinearMap.range f ≤ LinearMap.ker p := by
    rintro _ ⟨v, rfl⟩
    change n ⬝ᵥ (N4 T *ᵥ v) = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, sym, n0, zero_dotProduct]
  have kf : LinearMap.ker f = Submodule.span K {n} := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    exact (ker v).trans (exists_congr fun c => eq_comm)
  have rp : LinearMap.range p = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ?_
    obtain ⟨k, hk⟩ := Function.ne_iff.1 nz
    refine ⟨Pi.single k (c / n k), ?_⟩
    change n ⬝ᵥ Pi.single k (c / n k) = c
    rw [dotProduct_single, mul_div_cancel₀ c hk]
  have dims : finrank K (LinearMap.ker p) ≤ finrank K (LinearMap.range f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker p
    rw [kf, finrank_span_singleton nz] at h1
    rw [rp, finrank_top, finrank_self] at h2
    omega
  have eq := Submodule.eq_of_le_of_finrank_le le dims
  have : -vals χ ∈ LinearMap.range f := by
    rw [eq, LinearMap.mem_ker, map_neg]
    change -kappa n χ = 0
    rw [k0, neg_zero]
  obtain ⟨v, hv⟩ := this
  have hv' : N4 T *ᵥ v = -vals χ := hv
  set y : Fin 2 → F K 2 := ![(0 : K) • u3 K 0 + (-(v 2)) • u3 K 1,
    v 0 • u3 K 0 + v 1 • u3 K 1] with hy
  obtain ⟨D, Dx⟩ := exists_derivation y
  have Dmem : ∀ i, D (x i) ∈ deg K 2 (1 + 2) := by
    intro i
    rw [Dx]
    fin_cases i <;>
      exact add_mem (Submodule.smul_mem _ _ (u3_mem _)) (Submodule.smul_mem _ _ (u3_mem _))
  refine ⟨D, Dmem, eq_of_vals hχ (isDegForm_delta hT Dmem) ?_⟩
  have part := symm_part hT.isInv D (a := 0) (b := -(v 2)) (c := v 0) (e := v 1)
    (by rw [Dx]; rfl) (by rw [Dx]; rfl)
  rw [show ![v 0, v 1 - 0, - -(v 2)] = v by
    funext i; fin_cases i <;> simp, hv', neg_neg] at part
  rw [← part]
  rfl

/-- The substitution `xᵢ ↦ ζ xᵢ` multiplies the degree `a` by `ζ ^ a`. -/
lemma lin_scalar (ζ : K) {a : ℕ} {u : F K 2} (hu : u ∈ deg K 2 a) :
    lin (Matrix.toLin' (ζ • (1 : Matrix (Fin 2) (Fin 2) K))) u = ζ ^ a • u := by
  have lx : ∀ i : Fin 2,
      lin (Matrix.toLin' (ζ • (1 : Matrix (Fin 2) (Fin 2) K))) (x i) = ζ • x i := by
    intro i
    rw [lin_x, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      map_smul, vec_single]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  have words : ∀ l : List (Fin 2), l ≠ [] →
      lin (Matrix.toLin' (ζ • (1 : Matrix (Fin 2) (Fin 2) K))) (word l) =
        ζ ^ l.length • word l := by
    refine pos_induction (P := fun n u =>
      lin (Matrix.toLin' (ζ • (1 : Matrix (Fin 2) (Fin 2) K))) u = ζ ^ n • u)
      (fun i => by rw [pow_one]; exact lx i) ?_
    intro i n u _ _ ih
    rw [LieHom.map_lie, lx, ih, smul_lie, lie_smul, smul_smul, ← pow_succ']
  refine deg_induction (P := fun u =>
    lin (Matrix.toLin' (ζ • (1 : Matrix (Fin 2) (Fin 2) K))) u = ζ ^ a • u)
    (fun l hl => ?_) (by simp) (fun p q hp hq => by rw [map_add, hp, hq, smul_add])
    (fun c p hp => by rw [map_smul, hp, smul_comm]) hu
  have : l ≠ [] := by rintro rfl; simp at hl; omega
  exact hl ▸ words l this

/-- **A complete invariant.** If the kernel of `2 G + τ q0` is a line `K n` with `n` non isotropic,
`T + ψ` and `T + ψ'` are isometric iff `kappa n ψ ^ 4 = kappa n ψ' ^ 4`. -/
theorem isometric_add_iff_kappa [CharZero K] [IsAlgClosed K] (hT : IsDegForm 4 T)
    (hn : MidNondeg 4 T) (hψ : IsDegForm 3 ψ) (hψ' : IsDegForm 3 ψ') {n : Fin 3 → K}
    (ker : ∀ v, N4 T *ᵥ v = 0 ↔ ∃ c : K, v = c • n) (aniso : n 1 ^ 2 - 4 * n 0 * n 2 ≠ 0) :
    Isometric (isTopForm_add_six hT hψ').toIsInv (isTopForm_add_six hT hψ).toIsInv ↔
      kappa n ψ' ^ 4 = kappa n ψ ^ 4 := by
  have n0 : N4 T *ᵥ n = 0 := (ker n).2 ⟨1, (one_smul _ _).symm⟩
  have nz : n ≠ 0 := by rintro rfl; simp at aniso
  rw [isometric_add_iff hT hn hψ hψ']
  constructor
  · rintro ⟨g, D, Dmem, same, six⟩
    set G := LinearMap.toMatrix' g.toLinearMap with hG
    have gG : g.toLinearMap = Matrix.toLin' G := (LinearMap.mulVecLin_toMatrix' _).symm
    rw [gG] at same six
    have e : pullL (lin (Matrix.toLin' G)) ψ' =
        ψ + (T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2)) := by
      exact eq_of_middle (hψ'.pullL _) (hψ.add (isDegForm_delta hT Dmem)) fun u hu v hv =>
        six 3 3 rfl u hu v hv
    rw [← kappa_pow_four hT hn hψ' ker aniso G same, e]
    have add : ∀ a b : F K 2 →ₗ[K] F K 2 →ₗ[K] K, kappa n (a + b) = kappa n a + kappa n b := by
      intro a b
      rw [kappa, kappa, kappa, ← dotProduct_add]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [add, kappa_delta hT n0 Dmem, add_zero]
  · intro h4
    -- a scalar substitution matching the two values
    obtain ⟨ζ, z8, zk⟩ : ∃ ζ : K, ζ ^ 8 = 1 ∧ ζ ^ 6 * kappa n ψ' = kappa n ψ := by
      rcases eq_or_ne (kappa n ψ') 0 with h0 | h0
      · refine ⟨1, one_pow _, ?_⟩
        rw [h0] at h4 ⊢
        rw [zero_pow four_ne_zero] at h4
        rw [mul_zero, eq_zero_of_pow_eq_zero h4.symm]
      have h1 : kappa n ψ ≠ 0 := by
        intro h1
        rw [h1, zero_pow four_ne_zero] at h4
        exact h0 (eq_zero_of_pow_eq_zero h4)
      set r := kappa n ψ / kappa n ψ' with hr
      have r4 : r ^ 4 = 1 := by
        rw [hr, div_pow, ← h4, div_self (pow_ne_zero _ h0)]
      have r0 : r ≠ 0 := div_ne_zero h1 h0
      obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq r⁻¹ (n := 2) (by omega)
      refine ⟨ζ, ?_, ?_⟩
      · rw [show ζ ^ 8 = (ζ ^ 2) ^ 4 by ring, hζ, inv_pow, r4, inv_one]
      · have z6 : ζ ^ 6 = r := by
          rw [show ζ ^ 6 = (ζ ^ 2) ^ 3 by ring, hζ, inv_pow]
          exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, r4])
        rw [z6, hr, div_mul_cancel₀ _ h0]
    have zz : ζ ≠ 0 := by
      intro h
      rw [h] at z8
      simp at z8
    set G : Matrix (Fin 2) (Fin 2) K := ζ • 1 with hG
    have dG : G.det = ζ ^ 2 := by rw [hG, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
    let g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := LinearEquiv.smulOfUnit (Units.mk0 ζ zz)
    have gG : g.toLinearMap = Matrix.toLin' G := by
      refine LinearMap.ext fun a => ?_
      change ζ • a = Matrix.toLin' G a
      rw [hG, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    have same : pullL (lin (Matrix.toLin' G)) T = T := by
      refine eq_of_middle (hT.pullL _) hT fun u hu v hv => ?_
      change T (lin (Matrix.toLin' G) u) (lin (Matrix.toLin' G) v) = T u v
      rw [hG, lin_scalar ζ hu, lin_scalar ζ hv, map_smul, map_smul, LinearMap.smul_apply,
        smul_smul, ← pow_add, z8, one_smul]
    have kg : kappa n (pullL (lin (Matrix.toLin' G)) ψ') = kappa n ψ := by
      have R : R4 G = ζ ^ 4 • 1 := by
        have s : sym2 G = ζ ^ 2 • 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [sym2, hG] ; ring
        rw [R4, dG, s, smul_smul, ← pow_add]
      rw [kappa_pull hψ', R, Matrix.smul_mulVec, Matrix.one_mulVec, dG, kappa, smul_dotProduct,
        ← kappa, smul_eq_mul, ← mul_assoc, ← pow_add]
      exact zk
    have hp : IsDegForm 3 (pullL (lin (Matrix.toLin' G)) ψ') := hψ'.pullL _
    have diff : IsDegForm 3 (pullL (lin (Matrix.toLin' G)) ψ' - ψ) := hp.sub hψ
    have k0 : kappa n (pullL (lin (Matrix.toLin' G)) ψ' - ψ) = 0 := by
      have sub : ∀ a b : F K 2 →ₗ[K] F K 2 →ₗ[K] K, kappa n (a - b) = kappa n a - kappa n b := by
        intro a b
        rw [kappa, kappa, kappa, ← dotProduct_sub]
        congr 1
        funext i
        fin_cases i <;> rfl
      rw [sub, kg, sub_self]
    obtain ⟨D, Dmem, e⟩ := exists_delta_of_kappa hT ker nz diff k0
    refine ⟨g, D, Dmem, by rw [gG]; exact same, fun a b _ u _ v _ => ?_⟩
    rw [gG]
    have e' : pullL (lin (Matrix.toLin' G)) ψ' =
        ψ + (T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2)) := by
      rw [← e]
      abel
    exact LinearMap.congr_fun (LinearMap.congr_fun e' u) v

/-- Every value of `kappa` is taken. -/
lemma exists_kappa_eq [CharZero K] {n : Fin 3 → K} (nz : n ≠ 0) (c : K) :
    ∃ ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 3 ψ ∧ kappa n ψ = c := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 nz
  set s : Fin 3 → K := Pi.single k (c / n k) with hs
  have sym : (!![s 0, s 1; s 1, s 2] : Matrix (Fin 2) (Fin 2) K).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨ψ, hψ, e⟩ := surj23 _ sym
  have e' : ∀ i j : Fin 2,
      ψ (u3 K i) (u3 K j) = (!![s 0, s 1; s 1, s 2] : Matrix (Fin 2) (Fin 2) K) i j := by
    intro i j
    have w : ∀ i : Fin 2, (word (w23 i) : F K 2) = u3 K i := fun i => by
      fin_cases i <;> rfl
    rw [← w, ← w]
    exact e i j
  refine ⟨ψ, hψ, ?_⟩
  have v : vals ψ = s := by
    funext i
    fin_cases i <;> simp [vals, e']
  rw [kappa, v, hs, dotProduct_single, mul_div_cancel₀ c hk]

/-! ### Infinitely many algebras of dimension `13` -/

/-- There is a middle form over which there are infinitely many pairwise non isometric algebras of
dimension `13`. -/
theorem infinitely_many_thirteen [CharZero K] [IsAlgClosed K] :
    ∃ Φ : ℕ → (F K 2 →ₗ[K] F K 2 →ₗ[K] K), ∃ h : ∀ c, IsTopForm 4 (Φ c),
      (∀ c, MidNondeg 4 (Φ c)) ∧
      (∀ c c', ∀ u ∈ deg K 2 4, ∀ v ∈ deg K 2 4, Φ c u v = Φ c' u v) ∧
      ∀ c c', Isometric (h c).toIsInv (h c').toIsInv → c = c' := by
  -- the middle form
  set S : Matrix (Fin 3) (Fin 3) K := !![0, 0, 3; 0, 1, 0; 3, 0, 0] with hS
  have sS : S.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨T, hT, eT⟩ := surj24 S sS
  have GT : G4 T = S := by
    ext i j
    exact eT i j
  have nT : MidNondeg 4 T := by
    intro u hu h0
    obtain ⟨b, hb⟩ := (all_middle_forms_two_four (K := K)).1
    have hb' : ∀ i, (b i : F K 2) = w4 K i := hb
    have coords : u = ∑ i, b.repr ⟨u, hu⟩ i • w4 K i := by
      have := congrArg (deg K 2 4).subtype (b.sum_repr ⟨u, hu⟩)
      rw [map_sum] at this
      simp only [map_smul, Submodule.coe_subtype, hb'] at this
      exact this.symm
    set c := b.repr ⟨u, hu⟩ with hc
    have z : S *ᵥ c = 0 := by
      funext j
      have := h0 (w4 K j) (by rw [← hb']; exact (b j).2)
      rw [coords, map_sum, LinearMap.sum_apply] at this
      rw [← GT]
      simp only [mulVec, dotProduct, G4, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, hT.symm]
    have dS : S.det ≠ 0 := by
      have : S.det = -9 := by
        rw [hS, Matrix.det_fin_three]
        simp
        ring
      rw [this]
      norm_num
    have c0 : ⇑c = 0 := eq_zero_of_mulVec_eq_zero dS z
    rw [coords, c0]
    simp
  have N : N4 T = !![0, 0, 10; 0, 0, 0; 10, 0, 0] := by
    rw [N4, GT, hS]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q0] <;> norm_num
  set n : Fin 3 → K := ![0, 1, 0] with hn
  have ker : ∀ v, N4 T *ᵥ v = 0 ↔ ∃ c : K, v = c • n := by
    intro v
    rw [N]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
      refine ⟨v 1, ?_⟩
      funext i
      fin_cases i <;> simp [hn, h0, h2]
    · rintro ⟨c, rfl⟩
      funext i
      fin_cases i <;> simp [hn, mulVec, dotProduct, Fin.sum_univ_three]
  have aniso : n 1 ^ 2 - 4 * n 0 * n 2 ≠ 0 := by simp [hn]
  have nz : n ≠ 0 := by rintro h; rw [h] at aniso; simp at aniso
  choose ψ hψ kψ using fun c : ℕ => exists_kappa_eq (K := K) nz (c : K)
  refine ⟨fun c => T + ψ c, fun c => isTopForm_add_six hT (hψ c),
    fun c => midNondeg_add_six nT (hψ c), fun c c' u hu v hv => ?_, fun c c' iso => ?_⟩
  · simp only [LinearMap.add_apply, (hψ c).degree hu hv (by omega),
      (hψ c').degree hu hv (by omega)]
  · have := (isometric_add_iff_kappa hT nT (hψ c') (hψ c) ker aniso).1 iso
    rw [kψ, kψ] at this
    have e : c ^ 4 = c' ^ 4 := by exact_mod_cast this
    exact Nat.pow_left_injective four_ne_zero e

end MaximalQuadratic
