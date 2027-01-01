import QuadraticNote.FreeLie.Substitution

/-!
# The filtration by degree

`ge K d a` is the span of the elements of degree at least `a`. It is used to discard higher order
terms of substitutions which do not preserve the degrees.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

variable (K d) in
/-- Sums of elements of degrees `≥ a`. -/
def ge (a : ℕ) : Submodule K (F K d) := ⨆ n, ⨆ (_ : a ≤ n), deg K d n

lemma mem_ge {a n : ℕ} (h : a ≤ n) {u : F K d} (hu : u ∈ deg K d n) : u ∈ ge K d a :=
  Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem h hu)

/-- To prove something on `ge a` it suffices to treat sums and each degree `≥ a`. -/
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

/-- The bracket adds the filtration degrees. -/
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

lemma ge_le_of {a : ℕ} {S : Submodule K (F K d)} (h : ∀ n, a ≤ n → deg K d n ≤ S) :
    ge K d a ≤ S := iSup₂_le h

/-- The filtration decreases. -/
lemma ge_anti {a b : ℕ} (h : a ≤ b) : ge K d b ≤ ge K d a :=
  ge_le_of fun _ hn _ hu => mem_ge (h.trans hn) hu

/-- An element of `ge a` has a leading term of degree `a`. -/
lemma ge_split {a : ℕ} {u : F K d} (hu : u ∈ ge K d a) :
    ∃ y ∈ deg K d a, u - y ∈ ge K d (a + 1) := by
  have : ge K d a ≤ deg K d a ⊔ ge K d (a + 1) := ge_le_of fun n hn v hv => by
    rcases hn.eq_or_lt with rfl | hn
    · exact Submodule.mem_sup_left hv
    · exact Submodule.mem_sup_right (mem_ge (show a + 1 ≤ n by omega) hv)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (this hu)
  exact ⟨y, hy, by rwa [add_sub_cancel_left]⟩

end MaximalQuadratic

end
