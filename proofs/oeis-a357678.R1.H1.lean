import OMAReductions.R_oeis_a357678_R1
-- Credit: @shakayami (original proof).

theorem OMA.solution : OMA.R_oeis_a357678_R1.H1 := by
  intro n hn hp
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have hd := Odd.nat_add_dvd_pow_add_pow (10^2^k) 1 hm
  rw [one_pow, ← pow_mul] at hd
  have he := (hp.eq_one_or_self_of_dvd _ hd).resolve_left (by
    have : 0 < 10^2^k := by positivity
    omega)
  exact ⟨k, Nat.pow_right_injective (by decide : 2 ≤ 10) (by change 10^(2^k*m) = 10^2^k; omega)⟩
