import QuadraticNote.NonGraded.NormalForm
import QuadraticNote.NonGraded.Obstruction
import QuadraticNote.Classification.CyclicForm
import QuadraticNote.MainTheorem.Existence

/-!
# Two examples

* `(d, t) = (2, 5)`: there are no invariant forms of degree `5`, so every algebra is graded
  (`graded_of_two_five`).
* `(d, t) = (2, 9)`: there are three independent invariant forms of degree `9`, so some algebra of
  dimension `22` is not isometric to any graded one (`exists_not_graded_two_nine`). No counting
  formula is used.
-/

open LieModule Module MonoidAlgebra

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K]

local notation "x" => gen K
local notation "word" => wrd K

/-! ### Index 5, two generators -/

omit [CharZero K] in
/-- The degree `2` part of the free Lie algebra on two generators is a line. -/
lemma deg_two_two_le : deg K 2 2 ≤ K ∙ ⁅(x 0 : F K 2), (x 1 : F K 2)⁆ := by
  rw [deg, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  have s : ⁅(x 1 : F K 2), (x 0 : F K 2)⁆ = -⁅(x 0 : F K 2), (x 1 : F K 2)⁆ := (lie_skew _ _).symm
  have h := Submodule.mem_span_singleton_self (R := K) ⁅(x 0 : F K 2), (x 1 : F K 2)⁆
  fin_cases a <;> fin_cases b <;>
    simp only [wrd, Fin.zero_eta, Fin.mk_one, lie_self, s, SetLike.mem_coe, zero_mem, neg_mem_iff, h]

/-- A top form for `d = 2`, `m = 3` has no terms of degree `5`. -/
lemma degree_five_eq_zero {Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (h : IsInv Φ) {a b : ℕ}
    (hab : a + b = 5) {u v : F K 2} (hu : u ∈ deg K 2 a) (hv : v ∈ deg K 2 b) : Φ u v = 0 := by
  set z : F K 2 := ⁅(x 0 : F K 2), (x 1 : F K 2)⁆ with hz
  have base : ∀ k : Fin 2, Φ z ⁅x k, z⁆ = 0 := by
    intro k
    have h1 : Φ z ⁅x k, z⁆ = -Φ z ⁅x k, z⁆ := by
      conv_lhs => rw [← h.invariant, ← lie_skew, map_neg, LinearMap.neg_apply, h.symm]
    linear_combination (1 / 2 : K) * h1
  have two : ∀ u ∈ deg K 2 2, ∀ v ∈ deg K 2 3, Φ u v = 0 := by
    intro u hu v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (deg_two_two_le hu)
    suffices Φ z v = 0 by rw [← hz, map_smul, LinearMap.smul_apply, this, smul_zero]
    refine deg_induction (P := fun v => Φ z v = 0) (fun l hl => ?_) (by simp)
      (fun p q hp hq => by simp [hp, hq]) (fun c p hp => by simp [hp]) hv
    obtain ⟨k, l, rfl⟩ := List.exists_of_length_succ l hl
    have hl' : l.length = 2 := by simpa using hl
    have ml : (word l : F K 2) ∈ deg K 2 2 := by
      have := word_mem (K := K) l
      rwa [hl'] at this
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 (deg_two_two_le ml)
    have hne : l ≠ [] := by rintro rfl; simp at hl'
    rw [word_cons k hne, ← he, lie_smul, map_smul, ← hz, base k, smul_zero]
  have one : ∀ u ∈ deg K 2 1, ∀ v ∈ deg K 2 4, Φ u v = 0 := by
    intro u hu v hv
    refine deg_induction (P := fun v => Φ u v = 0) (fun l hl => ?_) (by simp)
      (fun p q hp hq => by simp [hp, hq]) (fun c p hp => by simp [hp]) hv
    obtain ⟨k, l, rfl⟩ := List.exists_of_length_succ l hl
    have hl' : l.length = 3 := by simpa using hl
    have hne : l ≠ [] := by rintro rfl; simp at hl'
    rw [word_cons k hne, ← h.invariant]
    have ml : (word l : F K 2) ∈ deg K 2 3 := by
      have := word_mem (K := K) l
      rwa [hl'] at this
    have mk2 : ⁅u, (x k : F K 2)⁆ ∈ deg K 2 2 := by
      have := lie_mem hu (x_mem (K := K) k)
      simpa only [Nat.reduceAdd] using this
    exact two _ mk2 _ ml
  have zero : ∀ w : F K 2, ∀ y ∈ deg K 2 0, Φ y w = 0 ∧ Φ w y = 0 := by
    intro w y hy
    rw [deg_zero, Submodule.mem_bot] at hy
    simp [hy]
  obtain rfl : b = 5 - a := by omega
  have ha : a ≤ 5 := by omega
  interval_cases a
  · exact (zero v u hu).1
  · exact one u hu v hv
  · exact two u hu v hv
  · rw [h.symm]; exact two v hv u hu
  · rw [h.symm]; exact one v hv u hu
  · exact (zero u v hv).2

/-- **Every** algebra with `d = 2`, index `5` and maximal dimension is graded. -/
theorem graded_of_two_five {Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (h : IsTopForm 3 Φ)
    (hn : MidNondeg 3 Φ) :
    ∃ (Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΨ : IsDegForm 3 Ψ), MidNondeg 3 Ψ ∧
      Isometric hΨ.isInv h.toIsInv := by
  obtain ⟨Ψ, h', n', iso, -, zero⟩ := normal_form h hn le_rfl (by omega)
  have hΨ : IsDegForm 3 Ψ :=
    { symm := h'.symm
      invariant := h'.invariant
      degree := fun {a b u v} hu hv hab => by
        rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
        · rcases eq_or_ne (a + b) 5 with e | e
          · exact degree_five_eq_zero h'.toIsInv e hu hv
          · exact zero a b (by omega) u hu v hv
        · exact h'.bounded hu hv hgt }
  exact ⟨Ψ, hΨ, n', iso⟩

/-! ### Index 9, two generators -/

omit [CharZero K] in
/-- A rotation invariant function supported on length `k` gives a form of degree `k`. -/
lemma isHom_cycForm {d k : ℕ} (φ : List (Fin d) → K) (hφ : ∀ a b, φ (a ++ b) = φ (b ++ a))
    (h0 : ∀ l, l.length ≠ k → φ l = 0) : IsHom k (cycForm φ) where
  symm u v := tau_mul_comm φ hφ _ _
  invariant u v w := by
    simp only [cycForm_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc (α v),
      tau_mul_comm φ hφ (α v), mul_assoc]
  degree {a b u v} hu hv hab := by
    rw [cycForm_apply, tau_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [h0, mul_zero]
    intro hl
    classical
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ hw)
    refine hab ?_
    have la : p.toList.length = a := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hp (α_homogeneous hu p.toList hne)
    have lb : q.toList.length = b := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hq (α_homogeneous hv q.toList hne)
    rw [← la, ← lb, ← hl, FreeMonoid.toList_mul, List.length_append]

/-- Three words of length `9`. -/
def w9 : Fin 3 → List (Fin 2) :=
  ![[0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 1, 1, 1, 1]]

/-- The invariant form of degree `9` given by the rotations of `w9 i`. -/
def form9 (i : Fin 3) : F K 2 →ₗ[K] F K 2 →ₗ[K] K := cycForm (cyc (w9 i))

omit [CharZero K] in
lemma isHom_form9 (i : Fin 3) : IsHom 9 (form9 (K := K) i) :=
  isHom_cycForm _ (cyc_comm _) fun _ hl => cyc_length (by fin_cases i <;> exact hl)

/-- Arguments separating the three forms. -/
def u9 : Fin 3 → Fin 2 := ![1, 0, 0]

/-- The second arguments separating the three forms. -/
def v9 : Fin 3 → List (Fin 2) :=
  ![[0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 0, 0, 1]]

set_option maxHeartbeats 4000000 in
-- brackets of length eight have up to 128 terms
omit [CharZero K] in
/-- The matrix of values of the three forms is diagonal. -/
lemma form9_values (i j : Fin 3) :
    form9 (K := K) i (x (u9 j)) (word (v9 j)) = if i = j then ![-2, 2, 2] i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [form9, w9, u9, v9, wrd, cycForm_apply, α_x, t, Ring.lie_def, mul_sub, sub_mul,
      MonoidAlgebra.single_mul_single, tau_single, cyc] <;> norm_num

omit [CharZero K] in
/-- Forms with a diagonal, invertible matrix of values on some pairs are independent. -/
lemma linearIndependent_of_values {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module K M] (f : ι → M →ₗ[K] M →ₗ[K] K) (a b : ι → M) (val : ι → K) (hval : ∀ i, val i ≠ 0)
    (e : ∀ i j, f i (a j) (b j) = if i = j then val i else 0) : LinearIndependent K f := by
  let L : (M →ₗ[K] M →ₗ[K] K) →ₗ[K] (ι → K) :=
    { toFun := fun φ j => φ (a j) (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : LinearIndependent K (L ∘ f) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, Pi.zero_apply, smul_eq_mul]
      at h
    change ∑ i, c i * f i (a j) (b j) = 0 at h
    simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact (mul_eq_zero.1 h).resolve_right (hval j)
  exact LinearIndependent.of_comp L hL

/-- The three forms of degree `9` are linearly independent. -/
lemma linearIndependent_form9 : LinearIndependent K (form9 (K := K)) :=
  linearIndependent_of_values (M := F K 2) form9 (fun j => x (u9 j)) (fun j => word (v9 j))
    ![-2, 2, 2] (fun i => by fin_cases i <;> norm_num) form9_values

/-- There is an algebra with `d = 2`, index `9` and dimension `22` which is not isometric to any
graded one. -/
theorem exists_not_graded_two_nine :
    ∃ (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΦ : IsTopForm 5 Φ), MidNondeg 5 Φ ∧
      ∀ (Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΨ : IsDegForm 5 Ψ),
        ¬ Isometric hΨ.isInv hΦ.toIsInv := by
  obtain ⟨T, hT, nT⟩ := exists_degForm (K := K) (d := 2) (m := 5) (by omega)
  set W := Submodule.span K (Set.range (form9 (K := K))) with hW
  have hom : ∀ ψ ∈ W, IsHom (2 * 5 - 1) ψ := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact isHom_form9 i
    | zero => exact
        { symm := fun _ _ => rfl
          invariant := fun _ _ _ => rfl
          degree := fun _ _ _ => rfl }
    | add a b _ _ ha hb => exact
        { symm := fun u v => by simp only [LinearMap.add_apply, ha.symm u v, hb.symm u v]
          invariant := fun u v w => by
            simp only [LinearMap.add_apply, ha.invariant u v w, hb.invariant u v w]
          degree := fun hu hv hab => by
            simp only [LinearMap.add_apply, ha.degree hu hv hab, hb.degree hu hv hab, add_zero] }
    | smul c a _ ha => exact
        { symm := fun u v => by simp only [LinearMap.smul_apply, ha.symm u v]
          invariant := fun u v w => by simp only [LinearMap.smul_apply, ha.invariant u v w]
          degree := fun hu hv hab => by
            simp only [LinearMap.smul_apply, ha.degree hu hv hab, smul_zero] }
  have hdim : 2 * finrank K (deg K 2 2) < finrank K W := by
    have h3 : finrank K W = 3 := by
      rw [hW, finrank_span_eq_card linearIndependent_form9, Fintype.card_fin]
    have h1 : finrank K (deg K 2 2) ≤ 1 :=
      (Submodule.finrank_mono deg_two_two_le).trans
        ((finrank_span_le_card _).trans (by simp))
    omega
  obtain ⟨ψ, -, hψ, no⟩ := exists_not_graded le_rfl (by omega) hT nT W hom hdim
  exact ⟨T + ψ, isTopForm_add hT hψ, midNondeg_add (by omega) nT hψ, no⟩

end MaximalQuadratic

end
