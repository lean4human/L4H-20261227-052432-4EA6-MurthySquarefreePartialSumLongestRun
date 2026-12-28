import Target
import Residues

theorem wishpool_solution : wishpool_target_prop := by
  have first := Murthy.early 0 (by decide)
  refine ⟨⟨0,?_⟩,?_⟩
  · intro j hj
    rw [Nat.zero_add,first,Murthy.early j hj]
  · rintro l ⟨i,h⟩
    by_contra! e
    have a1 := Murthy.safe (i+1) (by omega)
    rw [Murthy.step (i+0),h 0 (by omega)] at a1
    have a2 := Murthy.safe (i+2) (by omega)
    rw [Murthy.step (i+1),h 1 (by omega),Murthy.step (i+0),h 0 (by omega)] at a2
    have a3 := Murthy.safe (i+3) (by omega)
    rw [Murthy.step (i+2),h 2 (by omega),Murthy.step (i+1),h 1 (by omega),Murthy.step (i+0),h 0 (by omega)] at a3
    have a4 := Murthy.safe (i+4) (by omega)
    rw [Murthy.step (i+3),h 3 (by omega),Murthy.step (i+2),h 2 (by omega),Murthy.step (i+1),h 1 (by omega),Murthy.step (i+0),h 0 (by omega)] at a4
    have a5 := Murthy.safe (i+5) (by omega)
    rw [Murthy.step (i+4),h 4 (by omega),Murthy.step (i+3),h 3 (by omega),Murthy.step (i+2),h 2 (by omega),Murthy.step (i+1),h 1 (by omega),Murthy.step (i+0),h 0 (by omega)] at a5
    have a6 := Murthy.safe (i+6) (by omega)
    rw [Murthy.step (i+5),h 5 (by omega),Murthy.step (i+4),h 4 (by omega),Murthy.step (i+3),h 3 (by omega),Murthy.step (i+2),h 2 (by omega),Murthy.step (i+1),h 1 (by omega),Murthy.step (i+0),h 0 (by omega)] at a6
    have a7 := Murthy.safe (i+7) (by omega)
    rw [Murthy.step (i+6),h 6 (by omega),Murthy.step (i+5),h 5 (by omega),Murthy.step (i+4),h 4 (by omega),Murthy.step (i+3),h 3 (by omega),Murthy.step (i+2),h 2 (by omega),Murthy.step (i+1),h 1 (by omega),Murthy.step (i+0),h 0 (by omega)] at a7
    by_cases z : i = 0
    · subst i
      rw [first] at a7
      exact a7 rfl
    · have a0 := Murthy.safe i (by omega)
      simp only [Nat.add_zero] at a1 a2 a3 a4 a5 a6 a7
      let x := (murthyPrefix i).sum
      let y := murthyTerm i
      have hx : x % 4 < 4 := Nat.mod_lt _ (by decide)
      have hy : y % 4 < 4 := Nat.mod_lt _ (by decide)
      change x % 4 ≠ 0 at a0
      have v : x % 4 = (murthyPrefix i).sum % 4 := rfl
      have w : y % 4 = murthyTerm i % 4 := rfl
      have ex : x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      have ey : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      rw [v] at ex
      rw [w] at ey
      rcases ex with ex|ex|ex <;> rcases ey with ey|ey|ey|ey <;> omega
