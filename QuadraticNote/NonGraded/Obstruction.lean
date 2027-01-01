import QuadraticNote.FreeLie.Derivation
import QuadraticNote.NonGraded.TopForm

/-!
# The obstruction in degree `2m - 1`

If `n(T + ψ)` is isometric to a graded algebra, then `ψ` is the symmetric part of a derivation
(`mem_range_delta`). Hence if there are more than `d * dim F₂` independent invariant forms of degree
`2m - 1`, some algebra of maximal dimension is not isometric to a graded one
(`exists_not_graded`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

variable {m : ℕ} {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K}

variable (K d) in
/-- Derivations raising the degree of the generators by one. -/
def derOne : Submodule K (LieDerivation K (F K d) (F K d)) where
  carrier := {D | ∀ i, D (x i) ∈ deg K d 2}
  add_mem' ha hb i := add_mem (ha i) (hb i)
  zero_mem' _ := zero_mem _
  smul_mem' c _ ha i := Submodule.smul_mem _ c (ha i)

/-- The symmetric part of `D` with respect to `T`. -/
def delta (T : F K d →ₗ[K] F K d →ₗ[K] K) :
    derOne K d →ₗ[K] (F K d →ₗ[K] F K d →ₗ[K] K) where
  toFun D := T.comp (D.1 : F K d →ₗ[K] F K d) + T.compl₂ (D.1 : F K d →ₗ[K] F K d)
  map_add' D E := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change T (D.1 u + E.1 u) v + T u (D.1 v + E.1 v) =
      (T (D.1 u) v + T u (D.1 v)) + (T (E.1 u) v + T u (E.1 v))
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' c D := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change T (c • D.1 u) v + T u (c • D.1 v) = c * (T (D.1 u) v + T u (D.1 v))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

lemma delta_apply (T : F K d →ₗ[K] F K d →ₗ[K] K) (D : derOne K d) (u v : F K d) :
    delta T D u v = T (D.1 u) v + T u (D.1 v) := rfl

/-- A derivation in `derOne` raises every degree by one. -/
lemma derOne_degree {D : LieDerivation K (F K d) (F K d)} (hD : D ∈ derOne K d) {a : ℕ}
    {u : F K d} (hu : u ∈ deg K d a) : D u ∈ deg K d (a + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  have words : ∀ l : List (Fin d), l ≠ [] → D (word l) ∈ deg K d (l.length + 1) := by
    refine pos_induction (P := fun n u => D u ∈ deg K d (n + 1)) (fun i => hD i) ?_
    intro i n u _ hu ih
    rw [LieDerivation.apply_lie_eq_add]
    refine add_mem (lie_x_mem i ih) ?_
    rw [show n + 1 + 1 = 2 + n by omega]
    exact lie_mem (hD i) hu
  refine deg_induction (P := fun u => D u ∈ deg K d (a + 1)) (fun l hl => ?_) (by simp)
    (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun c p hp => by rw [map_smul]; exact Submodule.smul_mem _ c hp) hu
  have : l ≠ [] := by rintro rfl; simp at hl; omega
  exact hl ▸ words l this

/-- There are at most `d * dim F₂` independent such derivations. -/
lemma finrank_derOne_le : finrank K (derOne K d) ≤ d * finrank K (deg K d 2) := by
  let ev : derOne K d →ₗ[K] (Fin d → deg K d 2) :=
    { toFun := fun D i => ⟨D.1 (x i), D.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := fun D E e =>
    Subtype.ext (derivation_ext fun i => congrArg Subtype.val (congrFun e i))
  refine (LinearMap.finrank_le_finrank_of_injective inj).trans_eq ?_
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A form of degree `2m` plus one of degree `2m - 1` is a top form. -/
lemma isTopForm_add {T ψ : F K d →ₗ[K] F K d →ₗ[K] K} (hT : IsDegForm m T)
    (hψ : IsHom (2 * m - 1) ψ) : IsTopForm m (T + ψ) where
  symm u v := by simp only [LinearMap.add_apply, hT.symm u v, hψ.symm u v]
  invariant u v w := by simp only [LinearMap.add_apply, hT.invariant u v w, hψ.invariant u v w]
  bounded hu hv hab := by
    simp only [LinearMap.add_apply, hT.degree hu hv (by omega), hψ.degree hu hv (by omega),
      add_zero]

/-- Lower terms do not affect nondegeneracy in the middle. -/
lemma midNondeg_add {T ψ : F K d →ₗ[K] F K d →ₗ[K] K} (hm : 1 ≤ m) (hn : MidNondeg m T)
    (hψ : IsHom (2 * m - 1) ψ) : MidNondeg m (T + ψ) := by
  intro u hu h0
  refine hn u hu fun v hv => ?_
  have := h0 v hv
  rwa [LinearMap.add_apply, LinearMap.add_apply, hψ.degree hu hv (by omega), add_zero] at this

/-- An isometry onto a top algebra can be lifted to an endomorphism `Θ` of the free algebra, whose
part of degree one is an invertible linear substitution. -/
lemma exists_lift_isometry [CharZero K] (hd : 2 ≤ d) (hm : 2 ≤ m) (top : IsTopForm m Φ)
    (nd : MidNondeg m Φ) (hΨ : IsInv Ψ) (iso : Isometric hΨ top.toIsInv) :
    ∃ (Θ : F K d →ₗ⁅K⁆ F K d) (e : (Fin d → K) ≃ₗ[K] (Fin d → K)),
      (∀ u v, Φ (Θ u) (Θ v) = Ψ u v) ∧ ∀ a, Θ (vec a) - vec (e a) ∈ ge K d 2 := by
  obtain ⟨f, hf⟩ := iso
  have lift : ∀ i : Fin d, ∃ w, qmk top.toIsInv w = f (qmk hΨ (x i)) :=
    fun i => qmk_surjective _ _
  choose w hw using lift
  let Θ : F K d →ₗ⁅K⁆ F K d := FreeLieAlgebra.lift K w
  have Θx : ∀ i, Θ (x i) = w i := fun i => FreeLieAlgebra.lift_of_apply _ _
  have comm : ∀ u, qmk top.toIsInv (Θ u) = f (qmk hΨ u) := by
    intro u
    have : (qmk top.toIsInv).comp Θ = f.toLieHom.comp (qmk hΨ) :=
      FreeLieAlgebra.hom_ext fun i => by
        change qmk top.toIsInv (Θ (x i)) = f (qmk hΨ (x i))
        rw [Θx, hw]
    exact LieHom.congr_fun this u
  have forms : ∀ u v, Φ (Θ u) (Θ v) = Ψ u v := by
    intro u v
    rw [← qform_mk top.toIsInv, comm, comm, hf, qform_mk]
  -- the linear part of `Θ`
  choose c hc using fun i : Fin d => exists_vec (w i)
  set g : (Fin d → K) →ₗ[K] (Fin d → K) := (Pi.basisFun K (Fin d)).constr K c with hg
  have gx : ∀ i : Fin d, g (Pi.single i 1) = c i := by
    intro i
    rw [hg, ← Pi.basisFun_apply, Basis.constr_basis]
  have Θvec : ∀ a : Fin d → K, Θ (vec a) - vec (g a) ∈ ge K d 2 := by
    intro a
    have : (Submodule.mkQ (ge K d 2)) ∘ₗ ((Θ : F K d →ₗ[K] F K d) ∘ₗ vec) =
        (Submodule.mkQ (ge K d 2)) ∘ₗ (vec ∘ₗ g) := by
      refine (Pi.basisFun K (Fin d)).ext fun i => ?_
      simp only [LinearMap.comp_apply, Pi.basisFun_apply, vec_single, gx]
      change Submodule.mkQ (ge K d 2) (Θ (x i)) = _
      rw [Θx]
      exact (Submodule.Quotient.eq _).2 (hc i)
    exact (Submodule.Quotient.eq _).1 (LinearMap.congr_fun this a)
  have Θge : ∀ a, ∀ u ∈ deg K d a, Θ u ∈ ge K d a := by
    intro a u hu
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [deg_zero, Submodule.mem_bot] at hu
      simp [hu]
    have Θ1 : ∀ i, Θ (x i) ∈ ge K d 1 := by
      intro i
      have h1 : Θ (x i) - vec (c i) ∈ ge K d 1 := by
        rw [Θx]
        exact ge_anti (by omega) (hc i)
      have := add_mem h1 (mem_ge le_rfl (vec_mem (c i)))
      rwa [sub_add_cancel] at this
    have words : ∀ l : List (Fin d), l ≠ [] → Θ (word l) ∈ ge K d l.length := by
      refine pos_induction (P := fun n u => Θ u ∈ ge K d n) Θ1 ?_
      intro i n u _ _ ih
      rw [LieHom.map_lie, Nat.add_comm]
      exact lie_ge (Θ1 i) ih
    refine deg_induction (P := fun u => Θ u ∈ ge K d a) (fun l hl => ?_) (by simp)
      (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
      (fun s p hp => by rw [map_smul]; exact Submodule.smul_mem _ s hp) hu
    have : l ≠ [] := by rintro rfl; simp at hl; omega
    exact hl ▸ words l this
  have gsurj : Function.Surjective g := by
    intro b
    obtain ⟨z, hz⟩ := f.surjective (qmk top.toIsInv (vec b))
    obtain ⟨p, rfl⟩ := qmk_surjective hΨ z
    obtain ⟨a, ha⟩ := exists_vec p
    refine ⟨a, ?_⟩
    have h1 : Φ (Θ p) = Φ (vec b) := (qmk_eq_qmk top.toIsInv _ _).1 ((comm p).trans hz)
    have h2 : Θ (p - vec a) ∈ ge K d 2 := by
      refine ge_induction (P := fun u => Θ u ∈ ge K d 2) (by simp)
        (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
        (fun n hn u hu => ge_anti hn (Θge n u hu)) ha
    have h3 : vec (g a - b) = (0 : F K d) := by
      refine no_kernel top.toIsInv nd hd 1 le_rfl (by omega) _ (vec_mem _) fun v hv => ?_
      have gv : v ∈ ge K d (2 * m - 1) := mem_ge le_rfl hv
      have z1 := top.eq_zero_ge (by omega) (Θvec a) gv
      have z2 := top.eq_zero_ge (by omega) h2 gv
      rw [map_sub, LinearMap.sub_apply] at z1
      rw [map_sub, map_sub, LinearMap.sub_apply, h1] at z2
      rw [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, ← sub_eq_zero.1 z1,
        sub_eq_zero.1 z2]
    exact sub_eq_zero.1 (vec_injective (h3.trans (map_zero _).symm))
  have gbij : Function.Bijective g := ⟨LinearMap.injective_iff_surjective.2 gsurj, gsurj⟩
  exact ⟨Θ, LinearEquiv.ofBijective g gbij, forms, Θvec⟩

/-- An isometry from a graded algebra can be lifted to an endomorphism of the free algebra which is
the identity in degree one. -/
lemma exists_unipotent_lift [CharZero K] (hd : 2 ≤ d) (hm : 2 ≤ m) (top : IsTopForm m Φ)
    (nd : MidNondeg m Φ) (hΨ : IsDegForm m Ψ) (iso : Isometric hΨ.isInv top.toIsInv) :
    ∃ Θ : F K d →ₗ⁅K⁆ F K d, (∀ i, Θ (x i) - x i ∈ ge K d 2) ∧
      ∀ a b, a + b ≠ 2 * m → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ (Θ u) (Θ v) = 0 := by
  obtain ⟨Θ, e, forms, Θvec⟩ := exists_lift_isometry hd hm top nd hΨ.isInv iso
  let Θ' := Θ.comp (lin e.symm.toLinearMap)
  have Θ'x : ∀ i, Θ' (x i) - x i ∈ ge K d 2 := by
    intro i
    have := Θvec (e.symm (Pi.single i 1))
    rw [e.apply_symm_apply, vec_single] at this
    change Θ (lin e.symm.toLinearMap (x i)) - x i ∈ ge K d 2
    rw [lin_x]
    exact this
  refine ⟨Θ', Θ'x, fun a b hab u hu v hv => ?_⟩
  change Φ (Θ (lin e.symm.toLinearMap u)) (Θ (lin e.symm.toLinearMap v)) = 0
  rw [forms]
  exact hΨ.degree (lin_mem _ hu) (lin_mem _ hv) hab

/-- If `n(T + ψ)` is isometric to a graded algebra then `ψ` is the symmetric part of a
derivation. -/
theorem mem_range_delta [CharZero K] (hd : 2 ≤ d) (hm : 2 ≤ m)
    {T ψ : F K d →ₗ[K] F K d →ₗ[K] K} (hT : IsDegForm m T) (hn : MidNondeg m T)
    (hψ : IsHom (2 * m - 1) ψ) (hΨ : IsDegForm m Ψ)
    (iso : Isometric hΨ.isInv (isTopForm_add hT hψ).toIsInv) :
    ψ ∈ LinearMap.range (delta T) := by
  set Φ := T + ψ with hΦ
  have top : IsTopForm m Φ := isTopForm_add hT hψ
  have nd : MidNondeg m Φ := midNondeg_add (by omega) hn hψ
  obtain ⟨Θ', Θ'x, Θ'deg⟩ := exists_unipotent_lift hd hm top nd hΨ iso
  choose y ymem yz using fun i => ge_split (Θ'x i)
  obtain ⟨D, Dx⟩ := exists_derivation y
  have Dmem : D ∈ derOne K d := fun i => by rw [Dx]; exact ymem i
  have approx : ∀ a, ∀ u ∈ deg K d a, Θ' u - u - D u ∈ ge K d (a + 2) := by
    intro a u hu
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [deg_zero, Submodule.mem_bot] at hu
      simp [hu]
    have words : ∀ l : List (Fin d), l ≠ [] →
        Θ' (word l) - word l - D (word l) ∈ ge K d (l.length + 2) := by
      refine pos_induction (P := fun n u => Θ' u - u - D u ∈ ge K d (n + 2)) (fun i => ?_) ?_
      · rw [Dx]
        exact yz i
      · intro i n u _ hu ih
        set h := Θ' u - u - D u with hh
        set z := Θ' (x i) - x i - y i with hz
        have e1 : Θ' u = u + D u + h := by rw [hh]; abel
        have e2 : Θ' (x i) = x i + y i + z := by rw [hz]; abel
        have split : Θ' ⁅x i, u⁆ - ⁅x i, u⁆ - D ⁅x i, u⁆ =
            ⁅x i, h⁆ + ⁅y i, D u⁆ + ⁅y i, h⁆ + ⁅z, u⁆ + ⁅z, D u⁆ + ⁅z, h⁆ := by
          rw [LieHom.map_lie, LieDerivation.apply_lie_eq_add, Dx, e1, e2]
          simp only [add_lie, lie_add]
          abel
        have hx1 : x i ∈ ge K d 1 := mem_ge le_rfl (x_mem i)
        have hy2 : y i ∈ ge K d 2 := mem_ge le_rfl (ymem i)
        have hz3 : z ∈ ge K d 3 := yz i
        have hu1 : u ∈ ge K d n := mem_ge le_rfl hu
        have hDu : D u ∈ ge K d (n + 1) := mem_ge le_rfl (derOne_degree Dmem hu)
        rw [split]
        refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
        · exact ge_anti (by omega) (lie_ge hx1 ih)
        · exact ge_anti (by omega) (lie_ge hy2 hDu)
        · exact ge_anti (by omega) (lie_ge hy2 ih)
        · exact ge_anti (by omega) (lie_ge hz3 hu1)
        · exact ge_anti (by omega) (lie_ge hz3 hDu)
        · exact ge_anti (by omega) (lie_ge hz3 ih)
    refine deg_induction (P := fun u => Θ' u - u - D u ∈ ge K d (a + 2)) (fun l hl => ?_)
      (by simp) ?_ ?_ hu
    · have : l ≠ [] := by rintro rfl; simp at hl; omega
      exact hl ▸ words l this
    · intro p q hp hq
      have := add_mem hp hq
      rwa [show Θ' (p + q) - (p + q) - D (p + q) = (Θ' p - p - D p) + (Θ' q - q - D q) by
        rw [map_add, map_add]; abel]
    · intro s p hp
      rw [map_smul, map_smul, ← smul_sub, ← smul_sub]
      exact Submodule.smul_mem _ s hp
  have key : ∀ a b, a + b = 2 * m - 1 → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b,
      ψ u v + (T (D u) v + T u (D v)) = 0 := by
    intro a b hab u hu v hv
    have hDu := derOne_degree Dmem hu
    have hDv := derOne_degree Dmem hv
    have h0 : Φ (Θ' u) (Θ' v) = 0 := Θ'deg a b (by omega) u hu v hv
    set h := Θ' u - u - D u with hh
    set k := Θ' v - v - D v with hk
    have e1 : Θ' u = u + D u + h := by rw [hh]; abel
    have e2 : Θ' v = v + D v + k := by rw [hk]; abel
    have hh' : h ∈ ge K d (a + 2) := approx a u hu
    have hk' : k ∈ ge K d (b + 2) := approx b v hv
    have gu : u ∈ ge K d a := mem_ge le_rfl hu
    have gv : v ∈ ge K d b := mem_ge le_rfl hv
    have gDu : D u ∈ ge K d (a + 1) := mem_ge le_rfl hDu
    have gDv : D v ∈ ge K d (b + 1) := mem_ge le_rfl hDv
    have z1 := top.eq_zero_ge (by omega) gu hk'
    have z2 := top.eq_zero_ge (by omega) gDu gDv
    have z3 := top.eq_zero_ge (by omega) gDu hk'
    have z4 := top.eq_zero_ge (by omega) hh' gv
    have z5 := top.eq_zero_ge (by omega) hh' gDv
    have z6 := top.eq_zero_ge (by omega) hh' hk'
    rw [e1, e2] at h0
    simp only [map_add, LinearMap.add_apply, z1, z2, z3, z4, z5, z6, add_zero] at h0
    have t1 : Φ u v = ψ u v := by
      rw [hΦ, LinearMap.add_apply, LinearMap.add_apply, hT.degree hu hv (by omega), zero_add]
    have t2 : Φ (D u) v = T (D u) v := by
      rw [hΦ, LinearMap.add_apply, LinearMap.add_apply, hψ.degree hDu hv (by omega), add_zero]
    have t3 : Φ u (D v) = T u (D v) := by
      rw [hΦ, LinearMap.add_apply, LinearMap.add_apply, hψ.degree hu hDv (by omega), add_zero]
    rw [t1, t2, t3] at h0
    linear_combination h0
  have all : ∀ a b, ∀ u ∈ deg K d a, ∀ v ∈ deg K d b,
      ψ u v + (T (D u) v + T u (D v)) = 0 := by
    intro a b u hu v hv
    by_cases hab : a + b = 2 * m - 1
    · exact key a b hab u hu v hv
    rw [hψ.degree hu hv hab, hT.degree (derOne_degree Dmem hu) hv (by omega),
      hT.degree hu (derOne_degree Dmem hv) (by omega), add_zero, add_zero]
  refine ⟨-⟨D, Dmem⟩, ?_⟩
  rw [map_neg]
  refine neg_eq_of_add_eq_zero_left (LinearMap.ext fun u => LinearMap.ext fun v => ?_)
  change ψ u v + (T (D u) v + T u (D v)) = 0
  refine free_induction (P := fun u => ψ u v + (T (D u) v + T u (D v)) = 0) (by simp)
    (fun p q hp hq => ?_) (fun a u hu => ?_) u
  · simp only [map_add, LinearMap.add_apply]
    linear_combination hp + hq
  refine free_induction (P := fun v => ψ u v + (T (D u) v + T u (D v)) = 0) (by simp)
    (fun p q hp hq => ?_) (fun b v hv => all a b u hu v hv) v
  simp only [map_add]
  linear_combination hp + hq

/-- **Obstruction.** If `W` is a space of invariant forms of degree `2m - 1` with
`dim W > d · dim F₂`, then some algebra of maximal dimension is not isometric to a graded one. -/
theorem exists_not_graded [CharZero K] (hd : 2 ≤ d) (hm : 2 ≤ m)
    {T : F K d →ₗ[K] F K d →ₗ[K] K} (hT : IsDegForm m T) (hn : MidNondeg m T)
    (W : Submodule K (F K d →ₗ[K] F K d →ₗ[K] K)) (hW : ∀ ψ ∈ W, IsHom (2 * m - 1) ψ)
    (hdim : d * finrank K (deg K d 2) < finrank K W) :
    ∃ ψ ∈ W, ∃ hψ : IsHom (2 * m - 1) ψ,
      ∀ (Ψ : F K d →ₗ[K] F K d →ₗ[K] K) (hΨ : IsDegForm m Ψ),
        ¬ Isometric hΨ.isInv (isTopForm_add hT hψ).toIsInv := by
  have : FiniteDimensional K (derOne K d) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun D i => (⟨D.1 (x i), D.2 i⟩ : deg K d 2)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : derOne K d →ₗ[K] (Fin d → deg K d 2)) fun D E e => ?_
    exact Subtype.ext (derivation_ext fun i => congrArg Subtype.val (congrFun e i))
  have : ¬ W ≤ LinearMap.range (delta (K := K) (d := d) T) := by
    intro h
    have h1 := Submodule.finrank_mono h
    have h2 := LinearMap.finrank_range_le (delta (K := K) (d := d) T)
    have h3 := finrank_derOne_le (K := K) (d := d)
    omega
  obtain ⟨ψ, hψW, hψ⟩ := not_le_iff_exists_mem_notMem.1 this
  exact ⟨ψ, hψW, hW ψ hψW, fun Ψ hΨ iso =>
    hψ (mem_range_delta hd hm hT hn (hW ψ hψW) hΨ iso)⟩

end MaximalQuadratic

end
