import OMAReductions.R_oeis_a185023_R1_H2_R1

-- The first fourteen steps can be checked using the residues modulo powers of three.
-- The residual branches retain only inputs that fail every such check.

namespace A185023ResidueDynamics

open OMA.S_oeis_a185023 Finset

theorem one_step_add (n t : ℕ) :
    f (n+3*t) = f n + (if n % 3 = 0 then t else 4*t) := by
  unfold f
  have residues : (n+3*t) % 3 = n % 3 := by omega
  rw [residues]
  split_ifs <;> omega

/-- Shifting the input by a whole residue block shifts the kth iterate by a power of four. -/
theorem iterate_add_block (k n t : ℕ) :
    f^[k] (n+3^k*t) = f^[k] n + 4^((∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1))*t := by
  induction k generalizing n t with
  | zero => simp
  | succ k ih =>
    have changeInput : n+3^(k+1)*t = n+3^k*(3*t) := by rw [pow_succ]; ring
    rw [changeInput]
    simp only [Function.iterate_succ_apply']
    rw [ih n (3*t)]
    rw [show 4^((∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1))*(3*t) = 3*(4^((∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1))*t) by ring,
      one_step_add]
    simp only [sum_range_succ]
    split_ifs <;> simp [pow_add, mul_left_comm, mul_comm]

theorem next_residue_shift (k n t : ℕ) :
    f^[k] (n+3^k*t) % 3 = (f^[k] n+t) % 3 := by
  rw [iterate_add_block]
  have power : 4^((∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1)) ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow ((∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1))
  have h := (power.mul_right t).add_left (f^[k] n)
  rwa [one_mul] at h

theorem earlier_residue_unchanged {i k : ℕ} (less : i < k) (n t : ℕ) :
    f^[i] (n+3^k*t) % 3 = f^[i] n % 3 := by
  have kEq : i+(k-i) = k := by omega
  have block : n+3^k*t = n+3^i*(3^(k-i)*t) := by
    calc
      _ = n+3^(i+(k-i))*t := congrArg (fun exponent : ℕ => n+3^exponent*t) kEq.symm
      _ = _ := by rw [pow_add]; ring
  rw [block, next_residue_shift]
  have power : 3 ∣ (3:ℕ)^(k-i) := dvd_pow_self _ (by omega)
  have divis : (3^(k-i)*t) % 3 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left power t)
  omega

theorem nonmultipleCount_from_residue (k n : ℕ) :
    (∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1) = (∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1) := by
  apply sum_congr rfl
  intro i hi
  have less := mem_range.mp hi
  have h := earlier_residue_unchanged less (n % 3^k) (n/3^k)
  rw [Nat.mod_add_div] at h
  rw [h]

theorem stop_of_residue_certificate {n k : ℕ} (nLarge : 256 ≤ n)
    (certificate : 1025^((∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1)) <
      3^k * 256^((∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1))) :
    (4*n+1)^((∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1)) < 3^k * n^((∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1)) := by
  rw [← nonmultipleCount_from_residue] at certificate
  let s := (∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1)
  have base : (4*n+1)*256 ≤ 1025*n := by omega
  have power := Nat.pow_le_pow_left base s
  rw [mul_pow, mul_pow] at power
  apply Nat.lt_of_mul_lt_mul_right
  calc
    ((4*n+1)^s)*256^s ≤ 1025^s*n^s := power
    _ < (3^k*256^s)*n^s := Nat.mul_lt_mul_of_pos_right certificate
      (Nat.pow_pos (by omega : 0 < n))
    _ = (3^k*n^s)*256^s := by ring

end A185023ResidueDynamics

namespace OMA.R_oeis_a185023_R1_H2_R1_H4_R1

open OMA.S_oeis_a185023 A185023ResidueDynamics Finset

def H1 : Prop :=
  ∀ n : ℕ, 256 ≤ n → (n % 8 = 3 ∨ n % 8 = 5) →
    Function.Injective (fun i : ℕ => f^[i] n) →
    n % 9 ∉ ([2, 7] : List ℕ) →
    n % 27 ∉ ([5, 8, 19, 22] : List ℕ) →
    n % 81 ∉ ([4, 14, 26, 37, 44, 55, 67, 77] : List ℕ) →
    n % 3 = 1 →
    (∀ k ∈ Icc 1 14,
      let s := (∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1)
      3^k * 256^s ≤ 1025^s) →
    ∃ k : ℕ, 0 < k ∧
      let s := (∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1)
      (4*n+1)^s < 3^k*n^s

def H2 : Prop :=
  ∀ n : ℕ, 256 ≤ n → (n % 8 = 3 ∨ n % 8 = 5) →
    Function.Injective (fun i : ℕ => f^[i] n) →
    n % 9 ∉ ([2, 7] : List ℕ) →
    n % 27 ∉ ([5, 8, 19, 22] : List ℕ) →
    n % 81 ∉ ([4, 14, 26, 37, 44, 55, 67, 77] : List ℕ) →
    n % 3 = 2 →
    (∀ k ∈ Icc 1 14,
      let s := (∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1)
      3^k * 256^s ≤ 1025^s) →
    ∃ k : ℕ, 0 < k ∧
      let s := (∑ i ∈ range k, if f^[i] n % 3 = 0 then 0 else 1)
      (4*n+1)^s < 3^k*n^s

theorem main : H1 → H2 → OMA.R_oeis_a185023_R1_H2_R1.H4 := by
  intro inOne inTwo n nLarge nEight nThree inj nNine nTwentySeven nEightyOne
  by_cases early : ∃ k ∈ Icc 1 14,
      1025^((∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1)) < 3^k*256^((∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1))
  · obtain ⟨k, rangeK, valid⟩ := early
    exact ⟨k, by have := (mem_Icc.mp rangeK).1; omega, stop_of_residue_certificate nLarge valid⟩
  have late : ∀ k ∈ Icc 1 14,
      3^k*256^((∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1)) ≤ 1025^((∑ i ∈ range k, if f^[i] (n % 3^k) % 3 = 0 then 0 else 1)) := by
    intro k rangeK
    exact Nat.le_of_not_gt (fun valid => early ⟨k,rangeK,valid⟩)
  have residue : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases residue with one | two
  · exact inOne n nLarge nEight inj nNine nTwentySeven nEightyOne one late
  · exact inTwo n nLarge nEight inj nNine nTwentySeven nEightyOne two late

end OMA.R_oeis_a185023_R1_H2_R1_H4_R1
