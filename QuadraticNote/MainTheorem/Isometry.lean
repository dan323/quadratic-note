import QuadraticNote.MainTheorem.DegreeForm
import QuadraticNote.FreeLie.Filtration

/-!
# Part (d): isometry of graded algebras

`n(Φ)` and `n(Ψ)` are isometric exactly when an element of `GL_d` carries `Ψ` to `Φ`
(`isometric_iff`). In particular their middle forms are then isometric (`middle_isometric`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-- Pulling a form of degree `2m` back along a linear map of the generators. -/
def pull (g : (Fin d → K) →ₗ[K] (Fin d → K)) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) :
    F K d →ₗ[K] F K d →ₗ[K] K := Φ.compl₁₂ (lin g).toLinearMap (lin g).toLinearMap

lemma pull_apply (g : (Fin d → K) →ₗ[K] (Fin d → K)) (Φ : F K d →ₗ[K] F K d →ₗ[K] K)
    (u v : F K d) : pull g Φ u v = Φ (lin g u) (lin g v) := rfl

/-- The pull back of a form of degree `2m` is one again. -/
lemma IsDegForm.pull {Φ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsDegForm m Φ)
    (g : (Fin d → K) →ₗ[K] (Fin d → K)) : IsDegForm m (pull g Φ) where
  symm u v := h.symm _ _
  invariant u v w := by
    simp only [pull_apply, LieHom.map_lie]
    exact h.invariant _ _ _
  degree hu hv hab := h.degree (lin_mem g hu) (lin_mem g hv) hab

/-! ### The theorem -/

/-- **(d)** `n(Φ)` and `n(Ψ)` are isometric exactly when some `g ∈ GL_d` carries `Ψ` to `Φ`. -/
theorem isometric_iff [CharZero K] (hd : 2 ≤ d) (hm : 1 ≤ m)
    {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h1 : IsDegForm m Φ) (n1 : MidNondeg m Φ)
    (h2 : IsDegForm m Ψ) :
    (∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ a b, form h2 (f a) (f b) = form h1 a b) ↔
      ∃ g : (Fin d → K) ≃ₗ[K] (Fin d → K), ∀ u v, Ψ (lin g.toLinearMap u) (lin g.toLinearMap v) =
        Φ u v := by
  constructor
  · rintro ⟨f, hf⟩
    have lift : ∀ u : F K d, ∃ w, mk h2 w = f (mk h1 u) := fun u => mk_surjective h2 _
    choose w hw using lift
    have vecs : ∀ i : Fin d, ∃ a : Fin d → K, w (x i) - vec a ∈ ge K d 2 :=
      fun i => exists_vec (w (x i))
    choose c hc using vecs
    set g : (Fin d → K) →ₗ[K] (Fin d → K) := (Pi.basisFun K (Fin d)).constr K c with hg
    have gx : ∀ i : Fin d, lin g (x i) = vec (c i) := by
      intro i
      have : g (Pi.single i 1) = c i := by
        rw [hg, ← Pi.basisFun_apply, Basis.constr_basis]
      rw [lin_x, this]
    have approx : ∀ k, 1 ≤ k → ∀ u ∈ deg K d k,
        ∃ e ∈ ge K d (k + 1), f (mk h1 u) = mk h2 (lin g u + e) := by
      have key : ∀ l : List (Fin d), l ≠ [] →
          ∃ e ∈ ge K d (l.length + 1), f (mk h1 (word l)) = mk h2 (lin g (word l) + e) := by
        refine pos_induction
          (P := fun n u => ∃ e ∈ ge K d (n + 1), f (mk h1 u) = mk h2 (lin g u + e)) (fun i => ?_) ?_
        · refine ⟨w (x i) - vec (c i), hc i, ?_⟩
          rw [gx, add_sub_cancel, hw]
        · rintro i n u hn hu ⟨e, he, ih⟩
          have hgu : lin g u ∈ ge K d n := mem_ge le_rfl (lin_mem g hu)
          have hgx : vec (c i) ∈ ge K d 1 := mem_ge le_rfl (vec_mem _)
          refine ⟨⁅vec (c i), e⁆ + ⁅w (x i) - vec (c i), lin g u⁆ + ⁅w (x i) - vec (c i), e⁆,
            ?_, ?_⟩
          · refine add_mem (add_mem ?_ ?_) ?_
            · rw [show n + 1 + 1 = 1 + (n + 1) by omega]
              exact lie_ge hgx he
            · rw [show n + 1 + 1 = 2 + n by omega]
              exact lie_ge (hc i) hgu
            · have := lie_ge (hc i) he
              refine ge_induction (P := fun z => z ∈ ge K d (n + 1 + 1)) (zero_mem _)
                (fun _ _ => add_mem) (fun k hk z hz => mem_ge (by omega) hz) this
          · rw [mk_lie, LieEquiv.map_lie, ← hw (x i), ih, ← mk_lie, LieHom.map_lie, gx]
            congr 1
            conv_lhs => rw [← add_sub_cancel (vec (c i)) (w (x i))]
            rw [add_lie, lie_add, lie_add]
            abel
      intro k hk u hu
      refine deg_induction
        (P := fun u => ∃ e ∈ ge K d (k + 1), f (mk h1 u) = mk h2 (lin g u + e))
        (fun l hl => ?_) ⟨0, zero_mem _, by simp⟩ ?_ ?_ hu
      · have : l ≠ [] := by rintro rfl; simp at hl; omega
        exact hl ▸ key l this
      · rintro a b ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
        refine ⟨p + q, add_mem hp hq, ?_⟩
        rw [map_add, map_add, ep, eq, ← map_add, map_add (lin g), add_add_add_comm]
      · rintro s a ⟨p, hp, ep⟩
        refine ⟨s • p, Submodule.smul_mem _ s hp, ?_⟩
        rw [map_smul, map_smul, ep, ← map_smul, map_smul (lin g), smul_add]
    -- the higher terms do not contribute in the middle degree
    have vanish : ∀ a b, 2 * m < a + b → ∀ u ∈ ge K d a, ∀ v ∈ ge K d b, Ψ u v = 0 := by
      intro a b hab u hu v hv
      refine ge_induction (P := fun u => Ψ u v = 0) (by simp)
        (fun p q hp hq => by simp [hp, hq]) (fun i hi u hu => ?_) hu
      exact ge_induction (P := fun v => Ψ u v = 0) (by simp) (fun p q hp hq => by simp [hp, hq])
        (fun j hj v hv => h2.degree hu hv (by omega)) hv
    have mid : ∀ u ∈ deg K d m, ∀ v ∈ deg K d m, Φ u v = pull g Ψ u v := by
      intro u hu v hv
      obtain ⟨e, he, eu⟩ := approx m hm u hu
      obtain ⟨e', he', ev⟩ := approx m hm v hv
      have hgu : lin g u ∈ ge K d m := mem_ge le_rfl (lin_mem g hu)
      have hgv : lin g v ∈ ge K d m := mem_ge le_rfl (lin_mem g hv)
      have z1 := vanish m (m + 1) (by omega) _ hgu _ he'
      have z2 := vanish (m + 1) m (by omega) _ he _ hgv
      have z3 := vanish (m + 1) (m + 1) (by omega) _ he _ he'
      rw [← form_mk h1, ← hf, eu, ev, form_mk, pull_apply]
      simp [z1, z2, z3]
    have all : Φ = pull g Ψ := eq_of_middle h1 (h2.pull g) mid
    have ginj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      have h0 : lin g (vec a) = 0 := by rw [lin_vec, LinearMap.mem_ker.1 ha, map_zero]
      have : vec a = (0 : F K d) := by
        refine no_kernel h1.isInv n1 hd 1 le_rfl hm _ (vec_mem a) fun v _ => ?_
        rw [all, pull_apply, h0, map_zero, LinearMap.zero_apply]
      exact vec_injective (this.trans (map_zero _).symm)
    refine ⟨LinearEquiv.ofInjectiveEndo g ginj, fun u v => ?_⟩
    have : (LinearEquiv.ofInjectiveEndo g ginj).toLinearMap = g := LinearMap.ext fun _ => rfl
    rw [this, all, pull_apply]
  · rintro ⟨g, hg⟩
    have left : ∀ u : F K d, lin g.symm.toLinearMap (lin g.toLinearMap u) = u :=
      lin_lin fun a => g.symm_apply_apply a
    have right : ∀ u : F K d, lin g.toLinearMap (lin g.symm.toLinearMap u) = u :=
      lin_lin fun a => g.apply_symm_apply a
    let e : F K d ≃ₗ[K] F K d :=
      LinearEquiv.ofLinearMap (lin g.toLinearMap).toLinearMap (lin g.symm.toLinearMap).toLinearMap
        (LinearMap.ext right) (LinearMap.ext left)
    have hrad : (radical h1).toSubmodule.map (e : F K d →ₗ[K] F K d) =
        (radical h2).toSubmodule := by
      apply le_antisymm
      · rintro _ ⟨u, hu, rfl⟩
        change Ψ (lin g.toLinearMap u) = 0
        refine LinearMap.ext fun v => ?_
        rw [← right v, hg, show Φ u = 0 from hu, LinearMap.zero_apply, LinearMap.zero_apply]
      · intro v hv
        refine ⟨lin g.symm.toLinearMap v, ?_, right v⟩
        change Φ (lin g.symm.toLinearMap v) = 0
        refine LinearMap.ext fun u => ?_
        rw [← hg, right, show Ψ v = 0 from hv, LinearMap.zero_apply, LinearMap.zero_apply]
    let f : N h1 ≃ₗ[K] N h2 := Submodule.Quotient.equiv _ _ e hrad
    have fmk : ∀ u, f (mk h1 u) = mk h2 (lin g.toLinearMap u) := fun _ => rfl
    refine ⟨{ f with map_lie' := fun {a b} => ?_ }, fun a b => ?_⟩
    · obtain ⟨u, rfl⟩ := mk_surjective h1 a
      obtain ⟨v, rfl⟩ := mk_surjective h1 b
      change f ⁅mk h1 u, mk h1 v⁆ = ⁅f (mk h1 u), f (mk h1 v)⁆
      rw [← mk_lie, fmk, fmk, fmk, LieHom.map_lie, mk_lie]
    · obtain ⟨u, rfl⟩ := mk_surjective h1 a
      obtain ⟨v, rfl⟩ := mk_surjective h1 b
      change form h2 (f (mk h1 u)) (f (mk h1 v)) = form h1 (mk h1 u) (mk h1 v)
      rw [fmk, fmk, form_mk, form_mk, hg]

/-- Isometric algebras `n(Φ)`, `n(Ψ)` have isometric middle forms. -/
theorem middle_isometric [CharZero K] (hd : 2 ≤ d) (hm : 1 ≤ m)
    {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h1 : IsDegForm m Φ) (n1 : MidNondeg m Φ)
    (h2 : IsDegForm m Ψ)
    (h : ∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ a b, form h2 (f a) (f b) = form h1 a b) :
    ∃ e : deg K d m ≃ₗ[K] deg K d m, ∀ u v : deg K d m, Ψ (e u) (e v) = Φ u v := by
  obtain ⟨g, hg⟩ := (isometric_iff hd hm h1 n1 h2).1 h
  let l : deg K d m →ₗ[K] deg K d m :=
    (lin g.toLinearMap).toLinearMap.restrict fun _ hu => lin_mem g.toLinearMap hu
  have linj : Function.Injective l := by
    have left : ∀ u : F K d, lin g.symm.toLinearMap (lin g.toLinearMap u) = u :=
      lin_lin fun a => g.symm_apply_apply a
    intro u v huv
    apply Subtype.ext
    have := congrArg (fun w : deg K d m => lin g.symm.toLinearMap (w : F K d)) huv
    simpa [l, left] using this
  exact ⟨LinearEquiv.ofInjectiveEndo l linj, fun u v => hg u v⟩

end MaximalQuadratic

end
