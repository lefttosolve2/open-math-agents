import OMAStatements.S_mo_23916

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    let half := powModFuel f ((a * a) % m) (e / 2) m
    if e % 2 = 0 then half else (a * half) % m

private lemma powModFuel_eq : ∀ f a e m, e < 2 ^ f → powModFuel f a e m = a ^ e % m
  | 0, a, e, m, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModFuel]
  | f + 1, a, e, m, he => by
    have he' : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have ih := powModFuel_eq f ((a * a) % m) (e / 2) m he'
    simp only [powModFuel, ih]
    have hsq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [hsq]
    split_ifs with h
    · congr 2
      omega
    · have h1 : 2 * (e / 2) + 1 = e := by omega
      rw [Nat.mul_mod_mod, ← pow_succ', h1]

private lemma pow_mod_eq_pow_mod_mod {a k e m : ℕ} (hk : a ^ k % m = 1) :
    a ^ e % m = a ^ (e % k) % m := by
  conv_lhs => rw [← Nat.div_add_mod e k]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hk, one_pow, ← Nat.mul_mod, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have hfermat : 113317 ^ 622300 % 622301 = 1 := by
    rw [← powModFuel_eq 20 113317 622300 622301 (by decide)]
    rfl
  have hexp : 202000 ^ 102007 % 622300 = 86500 := by
    rw [← powModFuel_eq 17 202000 102007 622300 (by decide)]
    rfl
  have hfinal : 113317 ^ 86500 % 622301 = 151627 := by
    rw [← powModFuel_eq 17 113317 86500 622301 (by decide)]
    rfl
  rw [pow_mod_eq_pow_mod_mod hfermat, hexp, hfinal]
