import QuadraticNote.NonGraded.Examples
import QuadraticNote.NonGraded.Obstruction
import QuadraticNote.Classification.Thirteen

/-!
# Dimension 13: which algebras are graded

Let `d = 2`, `t = 7`, and let `A = opA b Φ` be the operator of the middle form. Every algebra with
this middle form is graded exactly when `-tr A / 2` is not an eigenvalue of `A`, that is when
`det (2 A + tr A) ≠ 0`.

* `graded_of_det_ne_zero`: if the determinant is not zero, every such algebra is graded.
* `exists_not_graded_of_det_eq_zero`: if it is zero, some such algebra is not isometric to any
  graded one.
* `exists_not_graded_thirteen`: such algebras exist.

The computation behind both is `symm_part`: a derivation raising degrees by `2` changes the block
`F₃ × F₃` of the form by `-q0 (2 A + tr A) v`.
-/

open LieModule Module Matrix

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-! ### Substitutions which are a derivation to first order -/

/-- A derivation with `D x_i` of degree `1 + s` raises every degree by `s`. -/
lemma derivation_degree {D : LieDerivation K (F K d) (F K d)} {s : ℕ}
    (hD : ∀ i, D (x i) ∈ deg K d (1 + s)) {a : ℕ} {u : F K d} (hu : u ∈ deg K d a) :
    D u ∈ deg K d (a + s) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  have words : ∀ l : List (Fin d), l ≠ [] → D (word l) ∈ deg K d (l.length + s) := by
    refine pos_induction (P := fun n u => D u ∈ deg K d (n + s)) (fun i => hD i) ?_
    intro i n u _ hu ih
    rw [LieDerivation.apply_lie_eq_add]
    refine add_mem ?_ ?_
    · rw [show n + 1 + s = n + s + 1 by omega]
      exact lie_x_mem i ih
    · rw [show n + 1 + s = 1 + s + n by omega]
      exact lie_mem (hD i) hu
  refine deg_induction (P := fun u => D u ∈ deg K d (a + s)) (fun l hl => ?_) (by simp)
    (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun c p hp => by rw [map_smul]; exact Submodule.smul_mem _ c hp) hu
  have : l ≠ [] := by rintro rfl; simp at hl; omega
  exact hl ▸ words l this

/-- If `θ x_i = x_i + D x_i` up to degree `s + 2`, then `θ u = u + D u` up to degree
`deg u + s + 1`. -/
lemma approx_derivation {θ : F K d →ₗ⁅K⁆ F K d} {D : LieDerivation K (F K d) (F K d)} {s : ℕ}
    (hs : 1 ≤ s) (hD : ∀ i, D (x i) ∈ deg K d (1 + s))
    (h : ∀ i, θ (x i) - x i - D (x i) ∈ ge K d (s + 2)) {a : ℕ} {u : F K d} (hu : u ∈ deg K d a) :
    θ u - u - D u ∈ ge K d (a + s + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  have words : ∀ l : List (Fin d), l ≠ [] →
      θ (word l) - word l - D (word l) ∈ ge K d (l.length + s + 1) := by
    refine pos_induction (P := fun n u => θ u - u - D u ∈ ge K d (n + s + 1)) (fun i => ?_) ?_
    · rw [show 1 + s + 1 = s + 2 by omega]
      exact h i
    · intro i n u _ hu ih
      set r := θ u - u - D u with hr
      set z := θ (x i) - x i - D (x i) with hz
      have e1 : θ u = u + D u + r := by rw [hr]; abel
      have e2 : θ (x i) = x i + D (x i) + z := by rw [hz]; abel
      have split : θ ⁅x i, u⁆ - ⁅x i, u⁆ - D ⁅x i, u⁆ =
          ⁅x i, r⁆ + ⁅D (x i), D u⁆ + ⁅D (x i), r⁆ + ⁅z, u⁆ + ⁅z, D u⁆ + ⁅z, r⁆ := by
        rw [LieHom.map_lie, LieDerivation.apply_lie_eq_add, e1, e2]
        simp only [add_lie, lie_add]
        abel
      have hx1 : x i ∈ ge K d 1 := mem_ge le_rfl (x_mem i)
      have hDx : D (x i) ∈ ge K d (1 + s) := mem_ge le_rfl (hD i)
      have hz2 : z ∈ ge K d (s + 2) := h i
      have hu1 : u ∈ ge K d n := mem_ge le_rfl hu
      have hDu : D u ∈ ge K d (n + s) := mem_ge le_rfl (derivation_degree hD hu)
      rw [split]
      refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
      · exact ge_anti (by omega) (lie_ge hx1 ih)
      · exact ge_anti (by omega) (lie_ge hDx hDu)
      · exact ge_anti (by omega) (lie_ge hDx ih)
      · exact ge_anti (by omega) (lie_ge hz2 hu1)
      · exact ge_anti (by omega) (lie_ge hz2 hDu)
      · exact ge_anti (by omega) (lie_ge hz2 ih)
  refine deg_induction (P := fun u => θ u - u - D u ∈ ge K d (a + s + 1)) (fun l hl => ?_)
    (by simp) ?_ ?_ hu
  · have : l ≠ [] := by rintro rfl; simp at hl; omega
    exact hl ▸ words l this
  · intro p q hp hq
    have := add_mem hp hq
    rwa [show θ (p + q) - (p + q) - D (p + q) = (θ p - p - D p) + (θ q - q - D q) by
      rw [map_add, map_add]; abel]
  · intro c p hp
    rw [map_smul, map_smul, ← smul_sub, ← smul_sub]
    exact Submodule.smul_mem _ c hp

/-- A substitution which is the identity in degree one moves the degree `a` by higher terms. -/
lemma sub_self_mem_ge {θ : F K d →ₗ⁅K⁆ F K d} (h : ∀ i, θ (x i) - x i ∈ ge K d 2) {a : ℕ}
    {u : F K d} (hu : u ∈ deg K d a) : θ u - u ∈ ge K d (a + 1) := by
  choose y ymem yz using fun i => ge_split (h i)
  obtain ⟨D, Dx⟩ := exists_derivation y
  have hD : ∀ i, D (x i) ∈ deg K d (1 + 1) := fun i => by
    rw [Dx]
    exact ymem i
  have hθ : ∀ i, θ (x i) - x i - D (x i) ∈ ge K d (1 + 2) := fun i => by
    rw [Dx]
    exact yz i
  have := add_mem (ge_anti (show a + 1 ≤ a + 1 + 1 by omega)
    (approx_derivation le_rfl hD hθ hu)) (mem_ge le_rfl (derivation_degree hD hu))
  rwa [sub_add_cancel] at this

/-- The effect of such a `θ` on a top form in the degrees `≥ 2m - s`. -/
lemma top_apply_derivation {Φ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsTopForm m Φ)
    {θ : F K d →ₗ⁅K⁆ F K d} {D : LieDerivation K (F K d) (F K d)} {s : ℕ} (hs : 1 ≤ s)
    (hD : ∀ i, D (x i) ∈ deg K d (1 + s))
    (hθ : ∀ i, θ (x i) - x i - D (x i) ∈ ge K d (s + 2)) {a b : ℕ} (hab : 2 * m ≤ a + b + s)
    {u v : F K d} (hu : u ∈ deg K d a) (hv : v ∈ deg K d b) :
    Φ (θ u) (θ v) = Φ u v + (Φ (D u) v + Φ u (D v)) := by
  set r := θ u - u - D u with hr
  set k := θ v - v - D v with hk
  have e1 : θ u = u + D u + r := by rw [hr]; abel
  have e2 : θ v = v + D v + k := by rw [hk]; abel
  have hr' : r ∈ ge K d (a + s + 1) := approx_derivation hs hD hθ hu
  have hk' : k ∈ ge K d (b + s + 1) := approx_derivation hs hD hθ hv
  have gu : u ∈ ge K d a := mem_ge le_rfl hu
  have gv : v ∈ ge K d b := mem_ge le_rfl hv
  have gDu : D u ∈ ge K d (a + s) := mem_ge le_rfl (derivation_degree hD hu)
  have gDv : D v ∈ ge K d (b + s) := mem_ge le_rfl (derivation_degree hD hv)
  have z1 := h.eq_zero_ge (by omega) gu hk'
  have z2 := h.eq_zero_ge (by omega) gDu gDv
  have z3 := h.eq_zero_ge (by omega) gDu hk'
  have z4 := h.eq_zero_ge (by omega) hr' gv
  have z5 := h.eq_zero_ge (by omega) hr' gDv
  have z6 := h.eq_zero_ge (by omega) hr' hk'
  rw [e1, e2]
  simp only [map_add, LinearMap.add_apply, z1, z2, z3, z4, z5, z6]
  ring

/-! ### The free Lie algebra on two generators in degrees `2` to `4` -/

variable (K) in
/-- The basis element `[x₀, x₁]` of degree `2`. -/
def z2 : F K 2 := ⁅(x 0 : F K 2), (x 1 : F K 2)⁆

variable (K) in
/-- The basis elements `[xᵢ, z]` of degree `3`. -/
def u3 (i : Fin 2) : F K 2 := ⁅x i, z2 K⁆

lemma z2_mem : z2 K ∈ deg K 2 2 := lie_mem (a := 1) (b := 1) (x_mem (K := K) (0 : Fin 2)) (x_mem (K := K) (1 : Fin 2))

lemma u3_mem (i : Fin 2) : u3 K i ∈ deg K 2 3 := lie_x_mem i z2_mem

lemma deg_three_le : deg K 2 3 ≤ Submodule.span K (Set.range (u3 K)) := by
  rw [deg, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have e : (fun i => (word (w23 i) : F K 2)) = u3 K := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  have := span23 (K := K) l hl
  rwa [e] at this

variable (K) in
/-- The basis words of degree `4`, as brackets. -/
def w4 (i : Fin 3) : F K 2 := word (w24 i)

lemma w4_zero : w4 K 0 = ⁅(x 0 : F K 2), u3 K 0⁆ := rfl

lemma w4_one : w4 K 1 = ⁅(x 1 : F K 2), u3 K 0⁆ := rfl

lemma w4_one' : ⁅(x 0 : F K 2), u3 K 1⁆ = w4 K 1 := jacobi01

lemma w4_two : w4 K 2 = ⁅(x 1 : F K 2), u3 K 1⁆ := rfl

/-- There are no invariant forms of degree `7` on two generators. -/
lemma degree_seven_eq_zero [CharZero K] {Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (h : IsInv Φ) {a b : ℕ}
    (hab : a + b = 7) {u v : F K 2} (hu : u ∈ deg K 2 a) (hv : v ∈ deg K 2 b) : Φ u v = 0 := by
  -- the values on `F₃ × F₄`
  set f : Fin 2 → Fin 2 → Fin 2 → K := fun k j l => Φ (u3 K k) ⁅x j, u3 K l⁆ with hf
  have anti : ∀ k j l, f k j l = -f l j k := by
    intro k j l
    change Φ (u3 K k) ⁅x j, u3 K l⁆ = -Φ (u3 K l) ⁅x j, u3 K k⁆
    rw [← h.invariant, ← lie_skew, map_neg, LinearMap.neg_apply, h.symm ⁅x j, u3 K k⁆]
  have swap : ∀ k, f k 0 1 = f k 1 0 := fun k => by
    change Φ (u3 K k) ⁅(x 0 : F K 2), u3 K 1⁆ = Φ (u3 K k) ⁅(x 1 : F K 2), u3 K 0⁆
    rw [w4_one', w4_one]
  have diag : ∀ k j, f k j k = 0 := fun k j => by
    linear_combination (1 / 2 : K) * anti k j k
  have zero : ∀ k j l, f k j l = 0 := by
    have h010 : f 0 1 0 = 0 := diag 0 1
    have h101 : f 1 0 1 = 0 := diag 1 0
    have h001 : f 0 0 1 = 0 := by rw [swap 0, h010]
    have h110 : f 1 1 0 = 0 := by rw [← swap 1, h101]
    have h100 : f 1 0 0 = 0 := by rw [anti 1 0 0, h001, neg_zero]
    have h011 : f 0 1 1 = 0 := by rw [anti 0 1 1, h110, neg_zero]
    intro k j l
    fin_cases k <;> fin_cases j <;> fin_cases l
    · exact diag 0 0
    · exact h001
    · exact h010
    · exact h011
    · exact h100
    · exact h101
    · exact h110
    · exact diag 1 1
  have three : ∀ u ∈ deg K 2 3, ∀ v ∈ deg K 2 4, Φ u v = 0 := by
    intro u hu v hv
    have key : ∀ k, Φ (u3 K k) v = 0 := by
      intro k
      refine deg_induction (P := fun v => Φ (u3 K k) v = 0) (fun l hl => ?_) (by simp)
        (fun p q hp hq => by simp [hp, hq]) (fun c p hp => by simp [hp]) hv
      obtain ⟨j, l, rfl⟩ := List.exists_of_length_succ l hl
      have hl' : l.length = 3 := by simpa using hl
      have hne : l ≠ [] := by rintro rfl; simp at hl'
      have ml : (word l : F K 2) ∈ deg K 2 3 := by
        have := word_mem (K := K) l
        rwa [hl'] at this
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (deg_three_le ml)
      rw [word_cons j hne, ← hc, lie_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lie_smul, map_smul, show Φ (u3 K k) ⁅x j, u3 K i⁆ = 0 from zero k j i, smul_zero]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (deg_three_le hu)
    simp [key]
  have two : ∀ u ∈ deg K 2 2, ∀ v ∈ deg K 2 5, Φ u v = 0 := by
    intro u hu v hv
    refine deg_induction (P := fun v => Φ u v = 0) (fun l hl => ?_) (by simp)
      (fun p q hp hq => by simp [hp, hq]) (fun c p hp => by simp [hp]) hv
    obtain ⟨k, l, rfl⟩ := List.exists_of_length_succ l hl
    have hl' : l.length = 4 := by simpa using hl
    have hne : l ≠ [] := by rintro rfl; simp at hl'
    rw [word_cons k hne, ← h.invariant]
    have m3 : ⁅u, (x k : F K 2)⁆ ∈ deg K 2 3 := by
      have := lie_mem hu (x_mem (K := K) k)
      simpa only [Nat.reduceAdd] using this
    have m4 : (word l : F K 2) ∈ deg K 2 4 := by
      have := word_mem (K := K) l
      rwa [hl'] at this
    exact three _ m3 _ m4
  have one : ∀ u ∈ deg K 2 1, ∀ v ∈ deg K 2 6, Φ u v = 0 := by
    intro u hu v hv
    refine deg_induction (P := fun v => Φ u v = 0) (fun l hl => ?_) (by simp)
      (fun p q hp hq => by simp [hp, hq]) (fun c p hp => by simp [hp]) hv
    obtain ⟨k, l, rfl⟩ := List.exists_of_length_succ l hl
    have hl' : l.length = 5 := by simpa using hl
    have hne : l ≠ [] := by rintro rfl; simp at hl'
    rw [word_cons k hne, ← h.invariant]
    have m2 : ⁅u, (x k : F K 2)⁆ ∈ deg K 2 2 := by
      have := lie_mem hu (x_mem (K := K) k)
      simpa only [Nat.reduceAdd] using this
    have m5 : (word l : F K 2) ∈ deg K 2 5 := by
      have := word_mem (K := K) l
      rwa [hl'] at this
    exact two _ m2 _ m5
  have nil : ∀ w : F K 2, ∀ y ∈ deg K 2 0, Φ y w = 0 ∧ Φ w y = 0 := by
    intro w y hy
    rw [deg_zero, Submodule.mem_bot] at hy
    simp [hy]
  obtain rfl : b = 7 - a := by omega
  have ha : a ≤ 7 := by omega
  interval_cases a
  · exact (nil v u hu).1
  · exact one u hu v hv
  · exact two u hu v hv
  · exact three u hu v hv
  · rw [h.symm]; exact three v hv u hu
  · rw [h.symm]; exact two v hv u hu
  · rw [h.symm]; exact one v hv u hu
  · exact (nil u v hv).2

/-! ### The main computation -/

/-- The matrix of `Φ` on the basis words of degree `4`. -/
def G4 (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => Φ (w4 K i) (w4 K j)

/-- `2 G + τ q0`, where `τ` is the trace of `q0⁻¹ G`. -/
def N4 (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) : Matrix (Fin 3) (Fin 3) K :=
  (2 : K) • G4 Φ + (G4 Φ 1 1 - G4 Φ 0 2) • q0

/-- The symmetric part of a derivation raising degrees by `2`, on the degree `3`: if
`D x₀ = a u₀ + b u₁` and `D x₁ = c u₀ + e u₁`, it is `-(2 G + τ q0) (c, e - a, -b)`. -/
lemma symm_part [CharZero K] {Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (h : IsInv Φ)
    (D : LieDerivation K (F K 2) (F K 2)) {a b c e : K}
    (h0 : D ((x 0 : F K 2)) = a • u3 K 0 + b • u3 K 1) (h1 : D ((x 1 : F K 2)) = c • u3 K 0 + e • u3 K 1) :
    ![Φ (D (u3 K 0)) (u3 K 0) + Φ (u3 K 0) (D (u3 K 0)),
      Φ (D (u3 K 0)) (u3 K 1) + Φ (u3 K 0) (D (u3 K 1)),
      Φ (D (u3 K 1)) (u3 K 1) + Φ (u3 K 1) (D (u3 K 1))] =
      -(N4 Φ *ᵥ ![c, e - a, -b]) := by
  -- `D z`
  have Dz : D (z2 K) = c • w4 K 0 + (e - a) • w4 K 1 + (-b) • w4 K 2 := by
    have hz : ⁅(x 0 : F K 2), (x 1 : F K 2)⁆ = z2 K := rfl
    rw [← hz, LieDerivation.apply_lie_eq_add, h0, h1]
    rw [show ⁅a • u3 K 0 + b • u3 K 1, (x 1 : F K 2)⁆ =
        -⁅(x 1 : F K 2), a • u3 K 0 + b • u3 K 1⁆ from (lie_skew _ _).symm]
    simp only [lie_add, lie_smul, w4_one', ← w4_zero, ← w4_one, ← w4_two]
    module
  -- moving a generator across
  have move : ∀ (p q : F K 2) (i : Fin 2), Φ ⁅x i, p⁆ q = -Φ p ⁅x i, q⁆ := by
    intro p q i
    rw [← lie_skew, map_neg, LinearMap.neg_apply, h.invariant]
  -- the values `Φ u_k [z, u_j]`
  set τ := G4 Φ 1 1 - G4 Φ 0 2 with hτ
  have anti : ∀ k j, Φ (u3 K k) ⁅z2 K, u3 K j⁆ = -Φ (u3 K j) ⁅z2 K, u3 K k⁆ := by
    intro k j
    rw [← h.invariant, h.symm, ← lie_skew, map_neg]
  have diag : ∀ k, Φ (u3 K k) ⁅z2 K, u3 K k⁆ = 0 := fun k => by
    linear_combination (1 / 2 : K) * anti k k
  have t01 : Φ (u3 K 0) ⁅z2 K, u3 K 1⁆ = τ := by
    have e1 : ⁅z2 K, u3 K 1⁆ = ⁅(x 0 : F K 2), w4 K 2⁆ - ⁅(x 1 : F K 2), w4 K 1⁆ := by
      have hz : ⁅(x 0 : F K 2), (x 1 : F K 2)⁆ = z2 K := rfl
      rw [w4_two, ← w4_one', ← hz, lie_lie]
    have m0 : ∀ q, Φ (u3 K 0) ⁅(x 0 : F K 2), q⁆ = -Φ (w4 K 0) q := fun q => by
      rw [w4_zero, move, neg_neg]
    have m1 : ∀ q, Φ (u3 K 0) ⁅(x 1 : F K 2), q⁆ = -Φ (w4 K 1) q := fun q => by
      rw [w4_one, move, neg_neg]
    rw [e1, map_sub, m0, m1, hτ]
    simp only [G4, Matrix.of_apply]
    ring
  have t10 : Φ (u3 K 1) ⁅z2 K, u3 K 0⁆ = -τ := by rw [anti, t01]
  -- `Φ (D u_i) u_j`
  have xu : ∀ i j : Fin 2, ⁅x i, u3 K j⁆ = w4 K ⟨i.val + j.val, by omega⟩ := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact w4_zero.symm
    · exact w4_one'
    · exact w4_one.symm
    · exact w4_two.symm
  have Du : ∀ i j : Fin 2, Φ (D (u3 K i)) (u3 K j) =
      Φ (D (x i)) ⁅z2 K, u3 K j⁆ - Φ (D (z2 K)) (w4 K ⟨i.val + j.val, by omega⟩) := by
    intro i j
    have hu : ⁅(x i : F K 2), z2 K⁆ = u3 K i := rfl
    rw [← hu, LieDerivation.apply_lie_eq_add, map_add, LinearMap.add_apply,
      move, xu, h.invariant (D (x i))]
    ring
  have Dz' : ∀ k, Φ (D (z2 K)) (w4 K k) = (G4 Φ *ᵥ ![c, e - a, -b]) k := by
    intro k
    rw [Dz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      mulVec, dotProduct, Fin.sum_univ_three, G4, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val]
    rw [h.symm (w4 K 0) (w4 K k), h.symm (w4 K 1) (w4 K k), h.symm (w4 K 2) (w4 K k)]
    ring
  have sym : ∀ i j, Φ (u3 K i) (D (u3 K j)) = Φ (D (u3 K j)) (u3 K i) := fun i j => h.symm _ _
  have v00 : Φ (D (u3 K 0)) (u3 K 0) = b * -τ - (G4 Φ *ᵥ ![c, e - a, -b]) 0 := by
    rw [Du, h0, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, diag, t10, Dz']
    simp
  have v01 : Φ (D (u3 K 0)) (u3 K 1) = a * τ - (G4 Φ *ᵥ ![c, e - a, -b]) 1 := by
    rw [Du, h0, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, t01, diag, Dz']
    simp
  have v10 : Φ (D (u3 K 1)) (u3 K 0) = e * -τ - (G4 Φ *ᵥ ![c, e - a, -b]) 1 := by
    rw [Du, h1, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, diag, t10, Dz']
    simp
  have v11 : Φ (D (u3 K 1)) (u3 K 1) = c * τ - (G4 Φ *ᵥ ![c, e - a, -b]) 2 := by
    rw [Du, h1, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, t01, diag, Dz']
    simp
  have hN : ∀ k, (N4 Φ *ᵥ ![c, e - a, -b]) k =
      2 * (G4 Φ *ᵥ ![c, e - a, -b]) k + τ * (q0 *ᵥ ![c, e - a, -b]) k := by
    intro k
    rw [N4, add_mulVec, smul_mulVec, smul_mulVec, ← hτ]
    rfl
  funext k
  rw [Pi.neg_apply, hN, sym 0 0, sym 0 1, sym 1 1, v00, v01, v10, v11]
  fin_cases k <;>
    simp [q0, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### Relation with the operator of the middle form -/

variable {Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K}

lemma G4_eq_gram (b : Basis (Fin 3) K (deg K 2 4)) (hb : ∀ i, (b i : F K 2) = word (w24 i)) :
    G4 Φ = gram b Φ := by
  ext i j
  rw [gram_apply, hb, hb]
  rfl

/-- `2 G + τ q0 = q0 (2 A + tr A)`. -/
lemma N4_eq [CharZero K] (h : IsInv Φ) (b : Basis (Fin 3) K (deg K 2 4))
    (hb : ∀ i, (b i : F K 2) = word (w24 i)) :
    N4 Φ = q0 * ((2 : K) • opA b Φ + (opA b Φ).trace • (1 : Matrix (Fin 3) (Fin 3) K)) := by
  have hq : q0 * opA b Φ = G4 Φ := by rw [q0_mul_opA, G4_eq_gram b hb]
  have inv : (q0 : Matrix (Fin 3) (Fin 3) K)⁻¹ = !![0, 0, -1 / 2; 0, 1, 0; -1 / 2, 0, 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have tr : (opA b Φ).trace = G4 Φ 1 1 - G4 Φ 0 2 := by
    have s : G4 Φ 2 0 = G4 Φ 0 2 := h.symm _ _
    rw [opA, ← G4_eq_gram b hb, inv]
    simp [Matrix.trace_fin_three, vecMul, dotProduct, Fin.sum_univ_three, s]
    ring
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hq, tr, N4]

lemma det_N4 [CharZero K] (h : IsInv Φ) (b : Basis (Fin 3) K (deg K 2 4))
    (hb : ∀ i, (b i : F K 2) = word (w24 i)) :
    (N4 Φ).det =
      -4 * ((2 : K) • opA b Φ + (opA b Φ).trace • (1 : Matrix (Fin 3) (Fin 3) K)).det := by
  rw [N4_eq h b hb, Matrix.det_mul, det_q0]

/-! ### The non degenerate case: everything is graded -/

/-- If `2 G + τ q0` is invertible, every algebra with this middle form is graded. -/
theorem graded_of_det_N4_ne_zero [CharZero K] (h : IsTopForm 4 Φ) (hn : MidNondeg 4 Φ)
    (hdet : (N4 Φ).det ≠ 0) :
    ∃ (Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΨ : IsDegForm 4 Ψ), MidNondeg 4 Ψ ∧
      Isometric hΨ.isInv h.toIsInv ∧ ∀ u ∈ deg K 2 4, ∀ v ∈ deg K 2 4, Ψ u v = Φ u v := by
  -- the parts of degrees `8` and `6`
  have quad : IsQuadratic (qform h.toIsInv) :=
    { symm := fun a b => by
        obtain ⟨u, rfl⟩ := qmk_surjective h.toIsInv a
        obtain ⟨v, rfl⟩ := qmk_surjective h.toIsInv b
        exact h.symm u v
      invariant := fun a b c => by
        obtain ⟨u, rfl⟩ := qmk_surjective h.toIsInv a
        obtain ⟨v, rfl⟩ := qmk_surjective h.toIsInv b
        obtain ⟨w, rfl⟩ := qmk_surjective h.toIsInv c
        exact h.invariant u v w
      nondegenerate := fun a ha => by
        obtain ⟨u, rfl⟩ := qmk_surjective h.toIsInv a
        exact (qmk_eq_zero h.toIsInv u).2 (LinearMap.ext fun v => ha (qmk h.toIsInv v)) }
  set T := leading 4 (qform h.toIsInv) (qmk h.toIsInv) with hTdef
  set ψ := leading 3 (qform h.toIsInv) (qmk h.toIsInv) with hψdef
  have hT : IsDegForm 4 T := isDegForm_leading _ _ quad
  have hψ : IsDegForm 3 ψ := isDegForm_leading _ _ quad
  have Teq : ∀ a b, a + b = 8 → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b, T u v = Φ u v := by
    intro a b hab u hu v hv
    rw [hTdef, leading_of_mem _ _ hu hv, ite_eq_left (by omega)]
    rfl
  have ψeq : ∀ a b, a + b = 6 → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b, ψ u v = Φ u v := by
    intro a b hab u hu v hv
    rw [hψdef, leading_of_mem _ _ hu hv, ite_eq_left (by omega)]
    rfl
  -- solve for the derivation
  set s : Fin 3 → K :=
    ![Φ (u3 K 0) (u3 K 0), Φ (u3 K 0) (u3 K 1), Φ (u3 K 1) (u3 K 1)] with hs
  set v : Fin 3 → K := -((N4 Φ)⁻¹ *ᵥ s) with hv
  have Nv : -(N4 Φ *ᵥ v) = s := by
    rw [hv, mulVec_neg, neg_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  set y : Fin 2 → F K 2 := ![(0 : K) • u3 K 0 + (-(v 2)) • u3 K 1,
    v 0 • u3 K 0 + v 1 • u3 K 1] with hy
  obtain ⟨D, Dx⟩ := exists_derivation y
  have Dmem : ∀ i, D (x i) ∈ deg K 2 (1 + 2) := by
    intro i
    rw [Dx]
    fin_cases i <;>
      exact add_mem (Submodule.smul_mem _ _ (u3_mem _)) (Submodule.smul_mem _ _ (u3_mem _))
  have Du : ∀ a, ∀ u ∈ deg K 2 a, D u ∈ deg K 2 (a + 2) := fun a u hu =>
    derivation_degree Dmem hu
  have part := symm_part h.toIsInv D (a := 0) (b := -(v 2)) (c := v 0) (e := v 1)
    (by rw [Dx]; rfl) (by rw [Dx]; rfl)
  rw [show ![v 0, v 1 - 0, - -(v 2)] = v by
    funext i; fin_cases i <;> simp, Nv] at part
  -- its symmetric part is the part of degree `6`
  have hS : IsDegForm 3 (T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2)) :=
    { symm := fun p q => by
        change T (D p) q + T p (D q) = T (D q) p + T q (D p)
        rw [hT.symm (D p) q, hT.symm p (D q), add_comm]
      invariant := fun p q r => by
        change T (D ⁅p, q⁆) r + T ⁅p, q⁆ (D r) = T (D p) ⁅q, r⁆ + T p (D ⁅q, r⁆)
        rw [LieDerivation.apply_lie_eq_add, LieDerivation.apply_lie_eq_add]
        simp only [map_add, LinearMap.add_apply, hT.invariant]
        abel
      degree := fun {a b p q} hp hq hab => by
        change T (D p) q + T p (D q) = 0
        rw [hT.degree (Du a p hp) hq (by omega), hT.degree hp (Du b q hq) (by omega), add_zero] }
  have eqS : ψ = T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2) := by
    refine eq_of_middle hψ hS fun p hp q hq => ?_
    have basis : ∀ i j : Fin 2, ψ (u3 K i) (u3 K j) =
        T (D (u3 K i)) (u3 K j) + T (u3 K i) (D (u3 K j)) := by
      have key : ∀ i j : Fin 2,
          T (D (u3 K i)) (u3 K j) + T (u3 K i) (D (u3 K j)) =
            Φ (D (u3 K i)) (u3 K j) + Φ (u3 K i) (D (u3 K j)) := fun i j => by
        rw [Teq 5 3 rfl _ (Du 3 _ (u3_mem i)) _ (u3_mem j),
          Teq 3 5 rfl _ (u3_mem i) _ (Du 3 _ (u3_mem j))]
      have e00 := congrFun part 0
      have e01 := congrFun part 1
      have e11 := congrFun part 2
      simp only [hs, cons_val_zero, cons_val_one, cons_val] at e00 e01 e11
      intro i j
      rw [ψeq 3 3 rfl _ (u3_mem i) _ (u3_mem j), key]
      fin_cases i <;> fin_cases j
      · exact e00.symm
      · exact e01.symm
      · change Φ (u3 K 1) (u3 K 0) = Φ (D (u3 K 1)) (u3 K 0) + Φ (u3 K 1) (D (u3 K 0))
        rw [h.symm (u3 K 1), ← e01, h.symm (D (u3 K 1)), h.symm (u3 K 1), add_comm]
      · exact e11.symm
    have : ψ.compl₁₂ (deg K 2 3).subtype (deg K 2 3).subtype =
        (T.comp (D : F K 2 →ₗ[K] F K 2) +
          T.compl₂ (D : F K 2 →ₗ[K] F K 2)).compl₁₂ (deg K 2 3).subtype (deg K 2 3).subtype := by
      have sp : ∀ w : deg K 2 3, ∃ c : Fin 2 → K, (w : F K 2) = ∑ i, c i • u3 K i := by
        intro w
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (deg_three_le w.2)
        exact ⟨c, hc.symm⟩
      refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
      obtain ⟨c, hc⟩ := sp p
      obtain ⟨c', hc'⟩ := sp q
      change ψ (p : F K 2) (q : F K 2) =
        (T.comp (D : F K 2 →ₗ[K] F K 2) + T.compl₂ (D : F K 2 →ₗ[K] F K 2))
          (p : F K 2) (q : F K 2)
      rw [hc, hc']
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [basis]
      rfl
    exact LinearMap.congr_fun (LinearMap.congr_fun this ⟨p, hp⟩) ⟨q, hq⟩
  -- remove it
  let θ : F K 2 →ₗ⁅K⁆ F K 2 := FreeLieAlgebra.lift K fun i => x i - D (x i)
  have θx : ∀ i, θ (x i) = x i - D (x i) := fun i => FreeLieAlgebra.lift_of_apply _ _
  have nD : ∀ i, (-D) (x i) ∈ deg K 2 (1 + 2) := fun i => by
    rw [LieDerivation.neg_apply]
    exact neg_mem (Dmem i)
  have θD : ∀ i, θ (x i) - x i - (-D) (x i) ∈ ge K 2 (2 + 2) := fun i => by
    rw [θx, LieDerivation.neg_apply, show x i - D (x i) - x i - -D (x i) = 0 by abel]
    exact zero_mem _
  have effect : ∀ a b, 6 ≤ a + b → ∀ u ∈ deg K 2 a, ∀ w ∈ deg K 2 b,
      Φ (θ u) (θ w) = Φ u w - (Φ (D u) w + Φ u (D w)) := by
    intro a b hab u hu w hw
    rw [top_apply_derivation h (by omega : 1 ≤ 2) nD θD (by omega) hu hw]
    simp only [LieDerivation.neg_apply, map_neg, LinearMap.neg_apply]
    ring
  have above : ∀ a b, 6 < a + b → ∀ u ∈ deg K 2 a, ∀ w ∈ deg K 2 b, Φ (θ u) (θ w) = Φ u w := by
    intro a b hab u hu w hw
    rw [effect a b (by omega) u hu w hw, h.bounded (Du a u hu) hw (by omega),
      h.bounded hu (Du b w hw) (by omega), add_zero, sub_zero]
  have six : ∀ a b, a + b = 6 → ∀ u ∈ deg K 2 a, ∀ w ∈ deg K 2 b, Φ (θ u) (θ w) = 0 := by
    intro a b hab u hu w hw
    rw [effect a b (by omega) u hu w hw, ← ψeq a b hab u hu w hw, eqS]
    change T (D u) w + T u (D w) - (Φ (D u) w + Φ u (D w)) = 0
    rw [Teq (a + 2) b (by omega) _ (Du a u hu) _ hw, Teq a (b + 2) (by omega) _ hu _ (Du b w hw),
      sub_self]
  have θup : ∀ a, ∀ u ∈ deg K 2 a, θ u - u ∈ ge K 2 (a + 1) := by
    intro a u hu
    have h1 := approx_derivation (by omega : 1 ≤ 2) nD θD hu
    have h2 : (-D) u ∈ ge K 2 (a + 1) := by
      rw [LieDerivation.neg_apply]
      exact neg_mem (mem_ge (by omega) (Du a u hu))
    have := add_mem (ge_anti (show a + 1 ≤ a + 2 + 1 by omega) h1) h2
    rwa [sub_add_cancel] at this
  have h2 : IsTopForm 4 (pullL θ Φ) :=
    { h.toIsInv.pullL θ with
      bounded := fun {a b u w} hu hw hab => by
        change Φ (θ u) (θ w) = 0
        rw [above a b (by omega) u hu w hw, h.bounded hu hw hab] }
  have n2 : MidNondeg 4 (pullL θ Φ) := by
    intro u hu h0
    refine hn u hu fun w hw => ?_
    rw [← above 4 4 (by omega) u hu w hw]
    exact h0 w hw
  obtain ⟨Ψ, h', n', iso, keep, low⟩ := normal_form h2 n2 le_rfl (by omega)
  have hΨ : IsDegForm 4 Ψ :=
    { symm := h'.symm
      invariant := h'.invariant
      degree := fun {a b u w} hu hw hab => by
        rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
        · rcases eq_or_ne (a + b) 7 with e7 | e7
          · exact degree_seven_eq_zero h'.toIsInv e7 hu hw
          rcases eq_or_ne (a + b) 6 with e6 | e6
          · rw [keep a b (by omega) u hu w hw]
            exact six a b e6 u hu w hw
          · exact low a b (by omega) u hu w hw
        · exact h'.bounded hu hw hgt }
  refine ⟨Ψ, hΨ, n', iso.trans (isometric_pullL h.toIsInv θ (surj_mod_radical h θ θup)),
    fun u hu v hv => ?_⟩
  rw [keep 4 4 (by omega) u hu v hv]
  exact above 4 4 (by omega) u hu v hv

/-- **All graded.** If `-tr A / 2` is not an eigenvalue of `A`, every algebra with this middle form
is isometric to a graded one. -/
theorem graded_of_det_ne_zero [CharZero K] (h : IsTopForm 4 Φ) (hn : MidNondeg 4 Φ)
    (b : Basis (Fin 3) K (deg K 2 4)) (hb : ∀ i, (b i : F K 2) = word (w24 i))
    (hdet : ((2 : K) • opA b Φ + (opA b Φ).trace • (1 : Matrix (Fin 3) (Fin 3) K)).det ≠ 0) :
    ∃ (Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΨ : IsDegForm 4 Ψ), MidNondeg 4 Ψ ∧
      Isometric hΨ.isInv h.toIsInv ∧ ∀ u ∈ deg K 2 4, ∀ v ∈ deg K 2 4, Ψ u v = Φ u v :=
  graded_of_det_N4_ne_zero h hn (by
    rw [det_N4 h.toIsInv b hb]
    exact mul_ne_zero (by norm_num) hdet)

/-! ### The degenerate case -/

/-- The substitution `exp (-ad h)` up to second order, for `h` of degree `1`. -/
lemma exp_approx [CharZero K] {h : F K d} (hh : h ∈ deg K d 1) {E : F K d →ₗ⁅K⁆ F K d}
    (hE : ∀ i, E (x i) = x i - ⁅h, x i⁆ + (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆) {a : ℕ} {u : F K d}
    (hu : u ∈ deg K d a) : E u - u + ⁅h, u⁆ - (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ ∈ ge K d (a + 3) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  have gh : h ∈ ge K d 1 := mem_ge le_rfl hh
  have words : ∀ l : List (Fin d), l ≠ [] →
      E (word l) - word l + ⁅h, word l⁆ - (2⁻¹ : K) • ⁅h, ⁅h, word l⁆⁆ ∈
        ge K d (l.length + 3) := by
    refine pos_induction
      (P := fun n u => E u - u + ⁅h, u⁆ - (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ ∈ ge K d (n + 3))
      (fun i => ?_) ?_
    · rw [hE, show x i - ⁅h, x i⁆ + (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆ - x i + ⁅h, x i⁆ -
        (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆ = 0 by abel]
      exact zero_mem _
    · intro i n u _ hu ih
      set r := E u - u + ⁅h, u⁆ - (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ with hr
      have e : E u = u - ⁅h, u⁆ + (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ + r := by rw [hr]; abel
      have gx : x i ∈ ge K d 1 := mem_ge le_rfl (x_mem i)
      have gu : u ∈ ge K d n := mem_ge le_rfl hu
      have gx1 := lie_ge gh gx
      have gx2 := lie_ge gh gx1
      have gu1 := lie_ge gh gu
      have gu2 := lie_ge gh gu1
      have half : (2⁻¹ : K) + 2⁻¹ = 1 := by norm_num
      have leib : ⁅h, ⁅h, ⁅x i, u⁆⁆⁆ =
          ⁅⁅h, ⁅h, x i⁆⁆, u⁆ + (2 : K) • ⁅⁅h, x i⁆, ⁅h, u⁆⁆ + ⁅x i, ⁅h, ⁅h, u⁆⁆⁆ := by
        rw [leibniz_lie h (x i) u, lie_add, leibniz_lie h ⁅h, x i⁆ u,
          leibniz_lie h (x i) ⁅h, u⁆, two_smul]
        abel
      have split : E ⁅x i, u⁆ - ⁅x i, u⁆ + ⁅h, ⁅x i, u⁆⁆ - (2⁻¹ : K) • ⁅h, ⁅h, ⁅x i, u⁆⁆⁆ =
          ⁅x i, r⁆ - ⁅⁅h, x i⁆, (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ + r⁆ -
            (2⁻¹ : K) • ⁅⁅h, ⁅h, x i⁆⁆, ⁅h, u⁆⁆ +
            (2⁻¹ : K) • ⁅⁅h, ⁅h, x i⁆⁆, (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ + r⁆ := by
        rw [LieHom.map_lie, hE, e, leib, leibniz_lie h (x i) u]
        simp only [add_lie, sub_lie, lie_add, lie_sub, smul_lie, lie_smul]
        module
      rw [split]
      have grr : (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ + r ∈ ge K d (n + 2) :=
        add_mem (Submodule.smul_mem _ _ (ge_anti (by omega) gu2)) (ge_anti (by omega) ih)
      refine add_mem (sub_mem (sub_mem ?_ ?_) (Submodule.smul_mem _ _ ?_))
        (Submodule.smul_mem _ _ ?_)
      · exact ge_anti (by omega) (lie_ge gx ih)
      · exact ge_anti (by omega) (lie_ge gx1 grr)
      · exact ge_anti (by omega) (lie_ge gx2 gu1)
      · exact ge_anti (by omega) (lie_ge gx2 grr)
  refine deg_induction
    (P := fun u => E u - u + ⁅h, u⁆ - (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ ∈ ge K d (a + 3))
    (fun l hl => ?_) (by simp) ?_ ?_ hu
  · have : l ≠ [] := by rintro rfl; simp at hl; omega
    exact hl ▸ words l this
  · intro p q hp hq
    have := add_mem hp hq
    rwa [show E (p + q) - (p + q) + ⁅h, p + q⁆ - (2⁻¹ : K) • ⁅h, ⁅h, p + q⁆⁆ =
        (E p - p + ⁅h, p⁆ - (2⁻¹ : K) • ⁅h, ⁅h, p⁆⁆) +
        (E q - q + ⁅h, q⁆ - (2⁻¹ : K) • ⁅h, ⁅h, q⁆⁆) by
      rw [map_add]
      simp only [lie_add]
      module]
  · intro c p hp
    have := Submodule.smul_mem _ c hp
    rwa [show E (c • p) - c • p + ⁅h, c • p⁆ - (2⁻¹ : K) • ⁅h, ⁅h, c • p⁆⁆ =
        c • (E p - p + ⁅h, p⁆ - (2⁻¹ : K) • ⁅h, ⁅h, p⁆⁆) by
      rw [map_smul]
      simp only [lie_smul]
      module]

/-- A form of degree `8` plus one of degree `6` is a top form. -/
lemma isTopForm_add_six {T ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (hT : IsDegForm 4 T)
    (hψ : IsDegForm 3 ψ) : IsTopForm 4 (T + ψ) where
  symm u v := by simp only [LinearMap.add_apply, hT.symm u v, hψ.symm u v]
  invariant u v w := by
    simp only [LinearMap.add_apply, hT.invariant u v w, hψ.invariant u v w]
  bounded hu hv hab := by
    simp only [LinearMap.add_apply, hT.degree hu hv (by omega), hψ.degree hu hv (by omega),
      add_zero]

lemma midNondeg_add_six {T ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (hn : MidNondeg 4 T)
    (hψ : IsDegForm 3 ψ) : MidNondeg 4 (T + ψ) := by
  intro u hu h0
  refine hn u hu fun v hv => ?_
  have := h0 v hv
  rwa [LinearMap.add_apply, LinearMap.add_apply, hψ.degree hu hv (by omega), add_zero] at this

/-- A substitution which is the identity in degree one can be composed with `exp (-ad h)` so that
its part raising degrees by one vanishes as well. -/
lemma exists_exp_normalisation [CharZero K] {Θ : F K 2 →ₗ⁅K⁆ F K 2}
    (Θx : ∀ i, Θ (x i) - x i ∈ ge K 2 2) :
    ∃ (h : F K 2) (E : F K 2 →ₗ⁅K⁆ F K 2) (D : LieDerivation K (F K 2) (F K 2)),
      h ∈ deg K 2 1 ∧
      (∀ i, E (x i) = x i - ⁅h, x i⁆ + (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆) ∧
      (∀ i, D (x i) ∈ deg K 2 (1 + 2)) ∧
      ∀ i, (Θ.comp E) (x i) - x i - D (x i) ∈ ge K 2 (2 + 2) := by
  -- its quadratic part is inner
  choose y ymem yz using fun i => ge_split (Θx i)
  have line : ∀ i, ∃ c : K, c • z2 K = y i := fun i =>
    Submodule.mem_span_singleton.1 (deg_two_two_le (ymem i))
  choose c hc using line
  set h : F K 2 := c 1 • (x 0 : F K 2) - c 0 • (x 1 : F K 2) with hh
  have h1 : h ∈ deg K 2 1 :=
    sub_mem (Submodule.smul_mem _ _ (x_mem 0)) (Submodule.smul_mem _ _ (x_mem 1))
  have hy : ∀ i, ⁅h, x i⁆ = y i := by
    intro i
    have s10 : ⁅(x 1 : F K 2), (x 0 : F K 2)⁆ = -z2 K := (lie_skew _ _).symm
    rw [← hc]
    fin_cases i
    · change ⁅h, (x 0 : F K 2)⁆ = c 0 • z2 K
      rw [hh, sub_lie, smul_lie, smul_lie, lie_self, s10, smul_zero, smul_neg, zero_sub, neg_neg]
    · change ⁅h, (x 1 : F K 2)⁆ = c 1 • z2 K
      rw [hh, sub_lie, smul_lie, smul_lie, lie_self, smul_zero, sub_zero, ← z2]
  -- compose with `exp (-ad h)`
  let E : F K 2 →ₗ⁅K⁆ F K 2 :=
    FreeLieAlgebra.lift K fun i => x i - ⁅h, x i⁆ + (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆
  have Ex : ∀ i, E (x i) = x i - ⁅h, x i⁆ + (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆ :=
    fun i => FreeLieAlgebra.lift_of_apply _ _
  -- the linear and quadratic parts of `Θ ∘ E` vanish
  have third : ∀ i, Θ (x i) - x i - y i ∈ ge K 2 3 := yz
  have gh : h ∈ ge K 2 1 := mem_ge le_rfl h1
  have gx : ∀ i : Fin 2, (x i : F K 2) ∈ ge K 2 1 := fun i => mem_ge le_rfl (x_mem i)
  set r := Θ h - h with hr
  have gr : r ∈ ge K 2 3 := by
    have e : r = c 1 • (Θ ((x 0 : F K 2)) - (x 0 : F K 2) - y 0) - c 0 • (Θ ((x 1 : F K 2)) - (x 1 : F K 2) - y 1) := by
      have cancel : c 1 • y 0 = c 0 • y 1 := by
        rw [← hc, ← hc, smul_smul, smul_smul, mul_comm]
      have e1 : r = c 1 • (Θ ((x 0 : F K 2)) - (x 0 : F K 2)) - c 0 • (Θ ((x 1 : F K 2)) - (x 1 : F K 2)) := by
        rw [hr, hh, map_sub, map_smul, map_smul]
        module
      rw [e1, smul_sub (c 1) (Θ ((x 0 : F K 2)) - (x 0 : F K 2)), smul_sub (c 0) (Θ ((x 1 : F K 2)) - (x 1 : F K 2)), cancel]
      abel
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ (third 0)) (Submodule.smul_mem _ _ (third 1))
  have Θh : Θ h = h + r := by rw [hr]; abel
  set y' : Fin 2 → F K 2 :=
    fun i => (Θ (x i) - x i - y i) - (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆ with hy'
  have gy' : ∀ i, y' i ∈ ge K 2 3 := fun i =>
    sub_mem (third i) (Submodule.smul_mem _ _ (ge_anti (by omega) (lie_ge gh (lie_ge gh (gx i)))))
  choose y3 y3mem y3z using fun i => ge_split (gy' i)
  obtain ⟨D, Dx⟩ := exists_derivation y3
  have Dmem : ∀ i, D (x i) ∈ deg K 2 (1 + 2) := fun i => by rw [Dx]; exact y3mem i
  have Θ'x : ∀ i, (Θ.comp E) (x i) - x i - D (x i) ∈ ge K 2 (2 + 2) := by
    intro i
    set t := Θ (x i) - x i - ⁅h, x i⁆ with ht
    have gt : t ∈ ge K 2 3 := by rw [ht, hy]; exact third i
    have Θxi : Θ (x i) = x i + ⁅h, x i⁆ + t := by rw [ht]; abel
    have gx1 := lie_ge gh (gx i)
    have gx2 := lie_ge gh gx1
    -- `Θ [h, x_i]` and `Θ [h, [h, x_i]]`
    set p := Θ ⁅h, x i⁆ - ⁅h, x i⁆ - ⁅h, ⁅h, x i⁆⁆ with hp
    have gxt : x i + ⁅h, x i⁆ + t ∈ ge K 2 1 :=
      add_mem (add_mem (gx i) (ge_anti (by omega) gx1)) (ge_anti (by omega) gt)
    have gp : p ∈ ge K 2 4 := by
      have e : p = ⁅h, t⁆ + ⁅r, x i + ⁅h, x i⁆ + t⁆ := by
        rw [hp, LieHom.map_lie, Θh, Θxi]
        simp only [add_lie, lie_add]
        abel
      rw [e]
      exact add_mem (ge_anti (by omega) (lie_ge gh gt)) (ge_anti (by omega) (lie_ge gr gxt))
    have Θ1 : Θ ⁅h, x i⁆ = ⁅h, x i⁆ + ⁅h, ⁅h, x i⁆⁆ + p := by rw [hp]; abel
    set q := Θ ⁅h, ⁅h, x i⁆⁆ - ⁅h, ⁅h, x i⁆⁆ with hq
    have gq : q ∈ ge K 2 4 := by
      have e : q = ⁅h, ⁅h, ⁅h, x i⁆⁆ + p⁆ + ⁅r, ⁅h, x i⁆ + ⁅h, ⁅h, x i⁆⁆ + p⁆ := by
        rw [hq, LieHom.map_lie, Θh, Θ1]
        simp only [add_lie, lie_add]
        abel
      rw [e]
      have i1 : ⁅h, ⁅h, x i⁆⁆ + p ∈ ge K 2 3 :=
        add_mem (ge_anti (by omega) gx2) (ge_anti (by omega) gp)
      have i2 : ⁅h, x i⁆ + ⁅h, ⁅h, x i⁆⁆ + p ∈ ge K 2 2 :=
        add_mem (add_mem (ge_anti (by omega) gx1) (ge_anti (by omega) gx2))
          (ge_anti (by omega) gp)
      exact add_mem (ge_anti (by omega) (lie_ge gh i1)) (ge_anti (by omega) (lie_ge gr i2))
    have Θ2 : Θ ⁅h, ⁅h, x i⁆⁆ = ⁅h, ⁅h, x i⁆⁆ + q := by rw [hq]; abel
    have total : (Θ.comp E) (x i) - x i - D (x i) = (y' i - y3 i) - p + (2⁻¹ : K) • q := by
      change Θ (E (x i)) - x i - D (x i) = _
      rw [Ex, map_add, map_sub, map_smul, Θ1, Θ2, Dx, hy']
      dsimp only
      rw [← hy]
      module
    rw [total]
    exact add_mem (sub_mem (y3z i) gp) (Submodule.smul_mem _ _ gq)
  exact ⟨h, E, D, h1, Ex, Dmem, Θ'x⟩

/-- Composing with `exp (-ad h)` does not change the part of degree `6` of a form whose terms of
degrees `7` and `8` are zero and invariant: here `P` has degrees `6` and `8`. -/
lemma exp_degree_six [CharZero K] {T ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (hT : IsDegForm 4 T)
    (hψ : IsDegForm 3 ψ) {h : F K 2} (h1 : h ∈ deg K 2 1) {E : F K 2 →ₗ⁅K⁆ F K 2}
    (Ex : ∀ i, E (x i) = x i - ⁅h, x i⁆ + (2⁻¹ : K) • ⁅h, ⁅h, x i⁆⁆) {a b : ℕ} (hab : a + b = 6)
    {u v : F K 2} (hu : u ∈ deg K 2 a) (hv : v ∈ deg K 2 b) : (T + ψ) (E u) (E v) = ψ u v := by
  set ru := E u - u + ⁅h, u⁆ - (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ with hru
  set rv := E v - v + ⁅h, v⁆ - (2⁻¹ : K) • ⁅h, ⁅h, v⁆⁆ with hrv
  have Eu : E u = u - ⁅h, u⁆ + (2⁻¹ : K) • ⁅h, ⁅h, u⁆⁆ + ru := by rw [hru]; abel
  have Ev : E v = v - ⁅h, v⁆ + (2⁻¹ : K) • ⁅h, ⁅h, v⁆⁆ + rv := by rw [hrv]; abel
  have gru : ru ∈ ge K 2 (a + 3) := exp_approx h1 Ex hu
  have grv : rv ∈ ge K 2 (b + 3) := exp_approx h1 Ex hv
  have hu1 : ⁅h, u⁆ ∈ deg K 2 (1 + a) := lie_mem h1 hu
  have hv1 : ⁅h, v⁆ ∈ deg K 2 (1 + b) := lie_mem h1 hv
  have hu2 : ⁅h, ⁅h, u⁆⁆ ∈ deg K 2 (1 + (1 + a)) := lie_mem h1 hu1
  have hv2 : ⁅h, ⁅h, v⁆⁆ ∈ deg K 2 (1 + (1 + b)) := lie_mem h1 hv1
  have gu : u ∈ ge K 2 a := mem_ge le_rfl hu
  have gv : v ∈ ge K 2 b := mem_ge le_rfl hv
  have gu1 : ⁅h, u⁆ ∈ ge K 2 (1 + a) := mem_ge le_rfl hu1
  have gv1 : ⁅h, v⁆ ∈ ge K 2 (1 + b) := mem_ge le_rfl hv1
  have gu2 : ⁅h, ⁅h, u⁆⁆ ∈ ge K 2 (1 + (1 + a)) := mem_ge le_rfl hu2
  have gv2 : ⁅h, ⁅h, v⁆⁆ ∈ ge K 2 (1 + (1 + b)) := mem_ge le_rfl hv2
  have top := isTopForm_add_six hT hψ
  have a1 : (T + ψ) u v = ψ u v := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hT.degree hu hv (by omega), zero_add]
  have odd : ∀ p q : F K 2, ∀ c e, p ∈ deg K 2 c → q ∈ deg K 2 e → c + e = 7 →
      (T + ψ) p q = 0 := fun p q c e hp hq h7 => by
    rw [LinearMap.add_apply, LinearMap.add_apply, hT.degree hp hq (by omega),
      hψ.degree hp hq (by omega), add_zero]
  have a2 := odd _ _ _ _ hu hv1 (by omega)
  have a3 := odd _ _ _ _ hu1 hv (by omega)
  have b1 := top.eq_zero_ge (by omega) gu grv
  have b2 := top.eq_zero_ge (by omega) gru gv
  have b3 := top.eq_zero_ge (by omega) gu1 gv2
  have b4 := top.eq_zero_ge (by omega) gu2 gv1
  have b5 := top.eq_zero_ge (by omega) gu2 gv2
  have b6 := top.eq_zero_ge (by omega) gu1 grv
  have b7 := top.eq_zero_ge (by omega) gu2 grv
  have b8 := top.eq_zero_ge (by omega) gru gv1
  have b9 := top.eq_zero_ge (by omega) gru gv2
  have b10 := top.eq_zero_ge (by omega) gru grv
  have move : ∀ p q : F K 2, (T + ψ) ⁅h, p⁆ q = -(T + ψ) p ⁅h, q⁆ := fun p q => by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, top.invariant]
  have m1 : (T + ψ) ⁅h, u⁆ ⁅h, v⁆ = -(T + ψ) u ⁅h, ⁅h, v⁆⁆ := move _ _
  have m2 : (T + ψ) ⁅h, ⁅h, u⁆⁆ v = (T + ψ) u ⁅h, ⁅h, v⁆⁆ := by rw [move, move, neg_neg]
  generalize hP : T + ψ = P at *
  rw [Eu, Ev]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, a1, a2, a3, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, m1, m2]
  ring

/-- If `2 G + τ q0` is singular, some algebra with this middle form is not graded. -/
theorem exists_not_graded_of_det_N4_eq_zero [CharZero K] {T : F K 2 →ₗ[K] F K 2 →ₗ[K] K}
    (hT : IsDegForm 4 T) (hn : MidNondeg 4 T) (hdet : (N4 T).det = 0) :
    ∃ ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 3 ψ ∧
      ∃ hΦ : IsTopForm 4 (T + ψ), MidNondeg 4 (T + ψ) ∧
        ∀ (Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΨ : IsDegForm 4 Ψ),
          ¬ Isometric hΨ.isInv hΦ.toIsInv := by
  -- a value not attained by `2 G + τ q0`
  have : ∃ s : Fin 3 → K, ∀ v, N4 T *ᵥ v ≠ s := by
    by_contra hc
    push Not at hc
    have sur : Function.Surjective (N4 T).mulVec := hc
    exact (Matrix.mulVec_surjective_iff_isUnit.1 sur |> (Matrix.isUnit_iff_isUnit_det _).1).ne_zero
      hdet
  obtain ⟨s, hs⟩ := this
  obtain ⟨ψ, hψ, vals⟩ := surj23 (K := K) !![s 0, s 1; s 1, s 2]
    (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  have ψu : ∀ i j : Fin 2, ψ (u3 K i) (u3 K j) = !![s 0, s 1; s 1, s 2] i j := by
    intro i j
    have e : ∀ i, (word (w23 i) : F K 2) = u3 K i := fun i => match i with
      | 0 => rfl
      | 1 => rfl
    rw [← e, ← e]
    exact vals i j
  have top := isTopForm_add_six hT hψ
  have nd := midNondeg_add_six hn hψ
  refine ⟨ψ, hψ, top, nd, fun Ψ hΨ iso => ?_⟩
  -- an endomorphism which is the identity in degree one
  obtain ⟨Θ, Θx, Θdeg⟩ := exists_unipotent_lift le_rfl (by omega : 2 ≤ 4) top nd hΨ iso
  set P := pullL Θ (T + ψ) with hP
  have hPd : IsDegForm 4 P :=
    { symm := (top.toIsInv.pullL Θ).symm
      invariant := (top.toIsInv.pullL Θ).invariant
      degree := fun hu hv hab => Θdeg _ _ hab _ hu _ hv }
  obtain ⟨h, E, D, h1, Ex, Dmem, Θ'x⟩ := exists_exp_normalisation Θx
  -- the part of degree `6`
  have six : ∀ a b, a + b = 6 → ∀ u ∈ deg K 2 a, ∀ v ∈ deg K 2 b,
      (T + ψ) u v + ((T + ψ) (D u) v + (T + ψ) u (D v)) = 0 := by
    intro a b hab u hu v hv
    rw [← top_apply_derivation top (by omega : 1 ≤ 2) Dmem Θ'x (by omega) hu hv]
    have zero : IsDegForm 3 (0 : F K 2 →ₗ[K] F K 2 →ₗ[K] K) :=
      { symm := fun _ _ => rfl, invariant := fun _ _ _ => rfl, degree := fun _ _ _ => rfl }
    have := exp_degree_six hPd zero h1 Ex hab hu hv
    rw [add_zero] at this
    exact this
  -- evaluate on the degree `3`
  have Du : ∀ i, D (u3 K i) ∈ deg K 2 5 := fun i => derivation_degree Dmem (u3_mem i)
  have D3 : ∀ i, ∃ c : Fin 2 → K, D (x i) = c 0 • u3 K 0 + c 1 • u3 K 1 := by
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (deg_three_le (Dmem i))
    exact ⟨c, by rw [← hc, Fin.sum_univ_two]⟩
  choose k hk using D3
  have part := symm_part hT.isInv D (hk 0) (hk 1)
  have key : ∀ i j : Fin 2,
      T (D (u3 K i)) (u3 K j) + T (u3 K i) (D (u3 K j)) = -ψ (u3 K i) (u3 K j) := by
    intro i j
    have := six 3 3 rfl _ (u3_mem i) _ (u3_mem j)
    simp only [LinearMap.add_apply, hT.degree (u3_mem i) (u3_mem j) (by omega : 3 + 3 ≠ 2 * 4),
      zero_add, hψ.degree (Du i) (u3_mem j) (by omega : 5 + 3 ≠ 2 * 3),
      hψ.degree (u3_mem i) (Du j) (by omega : 3 + 5 ≠ 2 * 3), add_zero] at this
    linear_combination this
  rw [key, key, key] at part
  refine hs ![k 1 0, k 1 1 - k 0 0, -(k 0 1)] ?_
  have e : ![-ψ (u3 K 0) (u3 K 0), -ψ (u3 K 0) (u3 K 1), -ψ (u3 K 1) (u3 K 1)] = -s := by
    funext i
    fin_cases i <;> simp [ψu]
  rw [e] at part
  exact (neg_inj.1 part).symm

/-- **Not all graded.** If `-tr A / 2` is an eigenvalue of `A`, some algebra with this middle form
is not isometric to any graded one. -/
theorem exists_not_graded_of_det_eq_zero [CharZero K] {T : F K 2 →ₗ[K] F K 2 →ₗ[K] K}
    (hT : IsDegForm 4 T) (hn : MidNondeg 4 T)
    (b : Basis (Fin 3) K (deg K 2 4)) (hb : ∀ i, (b i : F K 2) = word (w24 i))
    (hdet : ((2 : K) • opA b T + (opA b T).trace • (1 : Matrix (Fin 3) (Fin 3) K)).det = 0) :
    ∃ ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 3 ψ ∧
      ∃ hΦ : IsTopForm 4 (T + ψ), MidNondeg 4 (T + ψ) ∧
        ∀ (Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΨ : IsDegForm 4 Ψ),
          ¬ Isometric hΨ.isInv hΦ.toIsInv :=
  exists_not_graded_of_det_N4_eq_zero hT hn (by rw [det_N4 hT.isInv b hb, hdet, mul_zero])

/-- There is an algebra of dimension `13`, with two generators and index `7`, which is not
isometric to any graded one. -/
theorem exists_not_graded_thirteen [CharZero K] :
    ∃ (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΦ : IsTopForm 4 Φ), MidNondeg 4 Φ ∧
      ∀ (Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (hΨ : IsDegForm 4 Ψ),
        ¬ Isometric hΨ.isInv hΦ.toIsInv := by
  obtain ⟨b, hb⟩ := (all_middle_forms_two_four (K := K)).1
  -- eigenvalues `1, 2, -5`: the trace is `-2`
  set A : Matrix (Fin 3) (Fin 3) K := !![-3 / 2, 0, 7 / 2; 0, 1, 0; 7 / 2, 0, -3 / 2] with hA
  have adj : Aᵀ * q0 = q0 * A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, q0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have dA : A.det ≠ 0 := by
    have : A.det = -10 := by
      rw [hA, Matrix.det_fin_three]
      simp
      ring
    rw [this]
    norm_num
  obtain ⟨T, hT, nT, eA⟩ := exists_opA b hb A adj dA
  have deg0 : ((2 : K) • opA b T + (opA b T).trace • (1 : Matrix (Fin 3) (Fin 3) K)).det = 0 := by
    have tr : A.trace = -2 := by
      rw [hA, Matrix.trace_fin_three]
      simp
      ring
    rw [eA, tr]
    refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j => ?_
    fin_cases j <;> simp [hA]
  obtain ⟨ψ, -, hΦ, nd, no⟩ := exists_not_graded_of_det_eq_zero hT nT b hb deg0
  exact ⟨T + ψ, hΦ, nd, no⟩

end MaximalQuadratic

end
