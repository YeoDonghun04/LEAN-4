module
public import MIL.Common
public import Mathlib.Topology.MetricSpace.Basic

section
variable {α : Type*} [PartialOrder α]
variable (x y z : α)

#check x ≤ y
#check (le_refl x : x ≤ x)
#check (le_trans : x ≤ y → y ≤ z → x ≤ z)
#check (le_antisymm : x ≤ y → y ≤ x → x = y)


#check x < y
#check (lt_irrefl x : ¬ (x < x))
#check (lt_trans : x < y → y < z → x < z)
#check (lt_of_le_of_lt : x ≤ y → y < z → x < z)
#check (lt_of_lt_of_le : x < y → y ≤ z → x < z)

example : x < y ↔ x ≤ y ∧ x ≠ y :=
  lt_iff_le_and_ne

end

section
variable {α : Type*} [Lattice α]
variable (x y z : α)

#check x ⊓ y
#check (inf_le_left : x ⊓ y ≤ x)
#check (inf_le_right : x ⊓ y ≤ y)
#check (le_inf : z ≤ x → z ≤ y → z ≤ x ⊓ y)
#check x ⊔ y
#check (le_sup_left : x ≤ x ⊔ y)
#check (le_sup_right : y ≤ x ⊔ y)
#check (sup_le : x ≤ z → y ≤ z → x ⊔ y ≤ z)
/- ex 2.5.1 -/
example : x ⊓ y = y ⊓ x := by
  apply le_antisymm
  repeat
    exact le_inf inf_le_right inf_le_left

example : x ⊓ y ⊓ z = x ⊓ (y ⊓ z) := by
  apply le_antisymm
  · apply le_inf
    · trans x ⊓ y
      repeat
        apply inf_le_left
    apply le_inf
    · trans x ⊓ y
      · apply inf_le_left
      apply inf_le_right
    apply inf_le_right
  apply le_inf
  · apply le_inf
    · apply inf_le_left
    trans y ⊓ z
    · apply inf_le_right
    apply inf_le_left
  trans y ⊓ z
  repeat
    apply inf_le_right

example : x ⊔ y = y ⊔ x := by
  apply le_antisymm
  repeat
    exact sup_le le_sup_right le_sup_left

example : x ⊔ y ⊔ z = x ⊔ (y ⊔ z) := by
  apply le_antisymm
  · apply sup_le
    · apply sup_le
      · apply le_sup_left
      trans y ⊔ z
      · exact le_sup_left
      apply le_sup_right
    trans y ⊔ z
    repeat
      exact le_sup_right
  apply sup_le
  · trans x ⊔ y
    · exact le_sup_left
    exact le_sup_left
  apply sup_le
  · trans x ⊔ y
    · exact le_sup_right
    exact le_sup_left
  exact le_sup_right
/- ex.2.5.2 -/
theorem absorb1 : x ⊓ (x ⊔ y) = x := by
  exact le_antisymm (inf_le_left) (le_inf (le_refl x) le_sup_left)
theorem absorb2 : x ⊔ x ⊓ y = x := by
  exact le_antisymm (sup_le (le_refl x) inf_le_left) le_sup_left
end

section
variable {α : Type*} [DistribLattice α]
variable (x y z : α)

#check (inf_sup_left x y z : x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z)
#check (inf_sup_right x y z : (x ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z)
#check (sup_inf_left x y z : x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z))
#check (sup_inf_right x y z : x ⊓ y ⊔ z = (x ⊔ z) ⊓ (y ⊔ z))
end

section
variable {α : Type*} [Lattice α]
variable (a b c : α)
/- ex.2.5.3 -/
example (h : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) := by
  rw [h, inf_comm (a ⊔ b), absorb1, inf_comm (a ⊔ b), h, ← sup_assoc, inf_comm c, absorb2, inf_comm]
example (h : ∀ x y z : α, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  rw [h,sup_comm (a ⊓ b), absorb2, sup_comm (a ⊓ b), h, ← inf_assoc, sup_comm c, absorb1, sup_comm]
end

section
variable {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
variable (a b c : R)

#check (add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b)
#check (mul_pos : 0 < a → 0 < b → 0 < a * b)

#check (mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b)
/- ex.2.5.4 -/
example (h : a ≤ b) : 0 ≤ b - a := by
  rw [← neg_add_cancel a, sub_eq_add_neg, add_comm b]
  apply add_le_add_right h
example (h : 0 ≤ b - a) : a ≤ b := by
  rw [← add_zero a,← add_neg_cancel_left a b]
  apply add_le_add_right
  rw [add_comm, ← sub_eq_add_neg]
  exact h
example (h : a ≤ b) (h' : 0 ≤ c) : a * c ≤ b * c := by
  rw [← add_zero (a * c), ← add_neg_cancel_left (a * c) (b * c)]
  apply add_le_add_right
  rw [neg_add_eq_sub, ← sub_mul]
  apply mul_nonneg
  · rw [← neg_add_cancel a, sub_eq_add_neg, add_comm b]
    apply add_le_add_right h
  exact h'
end

section
variable {X : Type*} [MetricSpace X]
variable (x y z : X)

#check (dist_self x : dist x x = 0)
#check (dist_comm x y : dist x y = dist y x)
#check (dist_triangle x y z : dist x z ≤ dist x y + dist y z)

example (x y : X) : 0 ≤ dist x y := by
  have h : 0 ≤ dist x y + dist y x:= by
    rw [← dist_self x]
    apply dist_triangle
  linarith [dist_comm x y]
end
