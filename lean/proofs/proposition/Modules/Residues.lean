import Target
import Mathlib

namespace Murthy

theorem square (xs : List ℕ) : Squarefree (xs.sum + murthyNext xs) := by
  let s := {k : ℕ | 1 ≤ k ∧ k ∉ xs ∧ Squarefree (xs.sum + k)}
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (2*xs.sum+1)
  have a : s.Nonempty := by
    refine ⟨p-xs.sum,by omega,?_,?_⟩
    · intro h
      have := List.le_sum_of_mem h
      omega
    · rw [Nat.add_sub_of_le (by omega : xs.sum ≤ p)]
      exact pr.squarefree
  exact (Nat.sInf_mem a).2.2

theorem noFour {x : ℕ} (h : Squarefree x) : x % 4 ≠ 0 := by
  intro e
  have v := h 2 (show 2*2 ∣ x from Nat.dvd_of_mod_eq_zero e)
  exact (by decide : ¬ IsUnit (2 : ℕ)) v

theorem step (i : ℕ) :
    (murthyPrefix (i+1)).sum = (murthyPrefix i).sum + murthyTerm i := by
  rw [murthyPrefix,List.sum_cons,murthyTerm,add_comm]

theorem safe (i : ℕ) (h : 0 < i) : (murthyPrefix i).sum % 4 ≠ 0 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [step]
    exact noFour (square _)

theorem leastChoice {xs : List ℕ} {k : ℕ} (h : 1 ≤ k ∧ k ∉ xs ∧ Squarefree (xs.sum + k))
    (a : ∀ j ∈ List.range k, j = 0 ∨ j ∈ xs) : murthyNext xs = k := by
  apply IsLeast.csInf_eq
  refine ⟨h,?_⟩
  rintro j ⟨l,u,_⟩
  by_contra! e
  exact (a j (List.mem_range.mpr e)).elim (by omega) u

theorem early (j : ℕ) (hj : j < 6) : murthyTerm j = 1+j := by
  have p0 : murthyPrefix 0 = [] := by
    rfl
  have a0 : murthyNext [] = 1 := leastChoice (by decide +kernel) (by decide +kernel)
  have p1 : murthyPrefix 1 = [1] := by
    rw [murthyPrefix,p0,a0]
  have a1 : murthyNext [1] = 2 := leastChoice (by decide +kernel) (by decide +kernel)
  have p2 : murthyPrefix 2 = [2, 1] := by
    rw [murthyPrefix,p1,a1]
  have a2 : murthyNext [2, 1] = 3 := leastChoice (by decide +kernel) (by decide +kernel)
  have p3 : murthyPrefix 3 = [3, 2, 1] := by
    rw [murthyPrefix,p2,a2]
  have a3 : murthyNext [3, 2, 1] = 4 := leastChoice (by decide +kernel) (by decide +kernel)
  have p4 : murthyPrefix 4 = [4, 3, 2, 1] := by
    rw [murthyPrefix,p3,a3]
  have a4 : murthyNext [4, 3, 2, 1] = 5 := leastChoice (by decide +kernel) (by decide +kernel)
  have p5 : murthyPrefix 5 = [5, 4, 3, 2, 1] := by
    rw [murthyPrefix,p4,a4]
  have a5 : murthyNext [5, 4, 3, 2, 1] = 6 := leastChoice (by decide +kernel) (by decide +kernel)
  interval_cases j
  · rw [murthyTerm,p0,a0]
  · rw [murthyTerm,p1,a1]
  · rw [murthyTerm,p2,a2]
  · rw [murthyTerm,p3,a3]
  · rw [murthyTerm,p4,a4]
  · rw [murthyTerm,p5,a5]
end Murthy
