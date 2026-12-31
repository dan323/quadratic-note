import QuadraticNote.DegreeForm

/-!
**(d)** `n(Φ)` and `n(Ψ)` are isometric exactly when an element of `GL_d` carries `Ψ` to `Φ`.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-! ### The action of linear maps of the generators -/

/-- The element of degree one with coordinates `a`. -/
def vec : (Fin d → K) →ₗ[K] F K d := ∑ i : Fin d, (LinearMap.proj i).smulRight (x i)

lemma vec_apply (a : Fin d → K) : vec a = ∑ i, a i • (x i : F K d) := by
  simp [vec]

lemma vec_single (i : Fin d) : vec (Pi.single i 1) = (x i : F K d) := by
  rw [vec_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma vec_mem (a : Fin d → K) : vec a ∈ deg K d 1 := by
  rw [vec_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (x_mem i)

lemma vec_injective : Function.Injective (vec (K := K) (d := d)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  funext j
  have h := congrArg (fun u => (α (K := K) u).coeff (FreeMonoid.of j)) (LinearMap.mem_ker.1 ha)
  simp only [vec_apply, map_sum, map_smul, α_x, t, map_zero, MonoidAlgebra.coeff_zero,
    zero_apply] at h
  rw [MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single j] at h
  · simpa using h
  · intro i _ hi
    have : FreeMonoid.of i ≠ FreeMonoid.of j := fun e => hi (FreeMonoid.of_injective e)
    simp [Finsupp.single_eq_of_ne this.symm]
  · simp

/-- The endomorphism of the free Lie algebra induced by a linear map of the generators. -/
def lin (g : (Fin d → K) →ₗ[K] (Fin d → K)) : F K d →ₗ⁅K⁆ F K d :=
  FreeLieAlgebra.lift K fun i => vec (g (Pi.single i 1))

lemma lin_x (g : (Fin d → K) →ₗ[K] (Fin d → K)) (i : Fin d) :
    lin g (x i) = vec (g (Pi.single i 1)) := FreeLieAlgebra.lift_of_apply _ _

lemma lin_vec (g : (Fin d → K) →ₗ[K] (Fin d → K)) (a : Fin d → K) :
    lin g (vec a) = vec (g a) := by
  have : (lin g).toLinearMap ∘ₗ vec = vec ∘ₗ g := by
    refine (Pi.basisFun K (Fin d)).ext fun i => ?_
    simp [vec_single, lin_x]
  exact LinearMap.congr_fun this a

lemma lin_lin {g g' : (Fin d → K) →ₗ[K] (Fin d → K)} (h : ∀ a, g (g' a) = a) (u : F K d) :
    lin g (lin g' u) = u := by
  have : (lin g).comp (lin g') = LieHom.id := FreeLieAlgebra.hom_ext fun i => by
    change lin g (lin g' (x i)) = x i
    rw [lin_x, lin_vec, h, vec_single]
  exact LieHom.congr_fun this u

lemma lin_mem (g : (Fin d → K) →ₗ[K] (Fin d → K)) {k : ℕ} {u : F K d} (hu : u ∈ deg K d k) :
    lin g u ∈ deg K d k := by
  have key : ∀ l : List (Fin d), l ≠ [] → lin g (word l) ∈ deg K d l.length := by
    refine pos_induction (P := fun n u => lin g u ∈ deg K d n)
      (fun i => by rw [lin_x]; exact vec_mem _) ?_
    intro i n u _ _ ih
    rw [LieHom.map_lie, lin_x, Nat.add_comm]
    exact lie_mem (vec_mem _) ih
  refine deg_induction (P := fun u => lin g u ∈ deg K d k) (fun l hl => ?_) (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu
  rcases eq_or_ne l [] with rfl | h
  · simp [wrd]
  · exact hl ▸ key l h

/-- Pulling a form of degree `2m` back along a linear map of the generators. -/
def pull (g : (Fin d → K) →ₗ[K] (Fin d → K)) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) :
    F K d →ₗ[K] F K d →ₗ[K] K := Φ.compl₁₂ (lin g).toLinearMap (lin g).toLinearMap

lemma pull_apply (g : (Fin d → K) →ₗ[K] (Fin d → K)) (Φ : F K d →ₗ[K] F K d →ₗ[K] K)
    (u v : F K d) : pull g Φ u v = Φ (lin g u) (lin g v) := rfl

lemma IsDegForm.pull {Φ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsDegForm m Φ)
    (g : (Fin d → K) →ₗ[K] (Fin d → K)) : IsDegForm m (pull g Φ) where
  symm u v := h.symm _ _
  invariant u v w := by
    simp only [pull_apply, LieHom.map_lie]
    exact h.invariant _ _ _
  degree hu hv hab := h.degree (lin_mem g hu) (lin_mem g hv) hab

/-! ### Terms of higher degree -/

variable (K d) in
/-- Sums of elements of degrees `≥ a`. -/
def ge (a : ℕ) : Submodule K (F K d) := ⨆ n, ⨆ (_ : a ≤ n), deg K d n

lemma mem_ge {a n : ℕ} (h : a ≤ n) {u : F K d} (hu : u ∈ deg K d n) : u ∈ ge K d a :=
  Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem h hu)

lemma ge_induction {a : ℕ} {P : F K d → Prop} (h0 : P 0) (ha : ∀ u v, P u → P v → P (u + v))
    (hd : ∀ n, a ≤ n → ∀ u ∈ deg K d n, P u) {u : F K d} (hu : u ∈ ge K d a) : P u := by
  induction hu using Submodule.iSup_induction' with
  | mem n u hu =>
    induction hu using Submodule.iSup_induction' with
    | mem hn u hu => exact hd n hn u hu
    | zero => exact h0
    | add a b _ _ h h' => exact ha a b h h'
  | zero => exact h0
  | add a b _ _ h h' => exact ha a b h h'

lemma lie_ge {a b : ℕ} {u v : F K d} (hu : u ∈ ge K d a) (hv : v ∈ ge K d b) :
    ⁅u, v⁆ ∈ ge K d (a + b) := by
  refine ge_induction (P := fun u => ⁅u, v⁆ ∈ ge K d (a + b)) (by simp)
    (fun p q hp hq => by rw [add_lie]; exact add_mem hp hq) (fun n hn u hu => ?_) hu
  exact ge_induction (P := fun v => ⁅u, v⁆ ∈ ge K d (a + b)) (by simp)
    (fun p q hp hq => by rw [lie_add]; exact add_mem hp hq)
    (fun k hk v hv => mem_ge (Nat.add_le_add hn hk) (lie_mem hu hv)) hv

/-- Every element is one of degree one up to terms of degree at least two. -/
lemma exists_vec (u : F K d) : ∃ a : Fin d → K, u - vec a ∈ ge K d 2 := by
  refine free_induction (P := fun u => ∃ a : Fin d → K, u - vec a ∈ ge K d 2)
    ⟨0, by simp⟩ ?_ ?_ u
  · rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem ha hb⟩
  · intro n u hu
    rcases n with _ | _ | n
    · rw [deg_zero, Submodule.mem_bot] at hu
      exact ⟨0, by simp [hu]⟩
    · have : deg K d 1 ≤ LinearMap.range (vec (K := K) (d := d)) := by
        rw [deg, Submodule.span_le]
        rintro _ ⟨l, hl, rfl⟩
        obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hl
        exact ⟨Pi.single i 1, vec_single i⟩
      obtain ⟨a, rfl⟩ := this hu
      exact ⟨a, by simp⟩
    · exact ⟨0, by
        rw [map_zero, sub_zero]
        exact mem_ge (Nat.le_add_left 2 n) hu⟩

/-! ### The theorem -/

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
        refine no_kernel h1 n1 hd 1 le_rfl hm _ (vec_mem a) fun v _ => ?_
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
