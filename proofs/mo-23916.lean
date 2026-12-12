import OMAStatements.S_mo_23916

open OMA.S_mo_23916


namespace OMA.S_mo_23916

lemma zmod_pow_eq {a b n k : ℕ} (h : a ^ k % n = b % n) :
    (a : ZMod n) ^ k = b := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
  exact h

lemma exp_mod : (202000 : ZMod 622300) ^ 102007 = 86500 := by
  have h0 : (202000 : ZMod 622300) ^ 1 = 202000 := by norm_num
  have h1 : (202000 : ZMod 622300) ^ 2 = 411300 := by
    apply zmod_pow_eq
    norm_num
  have h2 : (202000 : ZMod 622300) ^ 4 = 413400 := by
    calc
      (202000 : ZMod 622300) ^ 4 = ((202000 : ZMod 622300) ^ 2) ^ 2 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul]
      _ = (411300 : ZMod 622300) ^ 2 := by rw [h1]
      _ = 413400 := by
        apply zmod_pow_eq
        norm_num
  have h3 : (202000 : ZMod 622300) ^ 8 = 422500 := by
    calc
      (202000 : ZMod 622300) ^ 8 = ((202000 : ZMod 622300) ^ 4) ^ 2 := by
        rw [show 8 = 4 * 2 by norm_num, pow_mul]
      _ = (413400 : ZMod 622300) ^ 2 := by rw [h2]
      _ = 422500 := by
        apply zmod_pow_eq
        norm_num
  have h4 : (202000 : ZMod 622300) ^ 16 = 117300 := by
    calc
      (202000 : ZMod 622300) ^ 16 = ((202000 : ZMod 622300) ^ 8) ^ 2 := by
        rw [show 16 = 8 * 2 by norm_num, pow_mul]
      _ = (422500 : ZMod 622300) ^ 2 := by rw [h3]
      _ = 117300 := by
        apply zmod_pow_eq
        norm_num
  have h5 : (202000 : ZMod 622300) ^ 32 = 237000 := by
    calc
      (202000 : ZMod 622300) ^ 32 = ((202000 : ZMod 622300) ^ 16) ^ 2 := by
        rw [show 32 = 16 * 2 by norm_num, pow_mul]
      _ = (117300 : ZMod 622300) ^ 2 := by rw [h4]
      _ = 237000 := by
        apply zmod_pow_eq
        norm_num
  have h6 : (202000 : ZMod 622300) ^ 64 = 202000 := by
    calc
      (202000 : ZMod 622300) ^ 64 = ((202000 : ZMod 622300) ^ 32) ^ 2 := by
        rw [show 64 = 32 * 2 by norm_num, pow_mul]
      _ = (237000 : ZMod 622300) ^ 2 := by rw [h5]
      _ = 202000 := by
        apply zmod_pow_eq
        norm_num
  have h7 : (202000 : ZMod 622300) ^ 128 = 411300 := by
    calc
      (202000 : ZMod 622300) ^ 128 = ((202000 : ZMod 622300) ^ 64) ^ 2 := by
        rw [show 128 = 64 * 2 by norm_num, pow_mul]
      _ = (202000 : ZMod 622300) ^ 2 := by rw [h6]
      _ = 411300 := by
        apply zmod_pow_eq
        norm_num
  have h8 : (202000 : ZMod 622300) ^ 256 = 413400 := by
    calc
      (202000 : ZMod 622300) ^ 256 = ((202000 : ZMod 622300) ^ 128) ^ 2 := by
        rw [show 256 = 128 * 2 by norm_num, pow_mul]
      _ = (411300 : ZMod 622300) ^ 2 := by rw [h7]
      _ = 413400 := by
        apply zmod_pow_eq
        norm_num
  have h9 : (202000 : ZMod 622300) ^ 512 = 422500 := by
    calc
      (202000 : ZMod 622300) ^ 512 = ((202000 : ZMod 622300) ^ 256) ^ 2 := by
        rw [show 512 = 256 * 2 by norm_num, pow_mul]
      _ = (413400 : ZMod 622300) ^ 2 := by rw [h8]
      _ = 422500 := by
        apply zmod_pow_eq
        norm_num
  have h10 : (202000 : ZMod 622300) ^ 1024 = 117300 := by
    calc
      (202000 : ZMod 622300) ^ 1024 = ((202000 : ZMod 622300) ^ 512) ^ 2 := by
        rw [show 1024 = 512 * 2 by norm_num, pow_mul]
      _ = (422500 : ZMod 622300) ^ 2 := by rw [h9]
      _ = 117300 := by
        apply zmod_pow_eq
        norm_num
  have h11 : (202000 : ZMod 622300) ^ 2048 = 237000 := by
    calc
      (202000 : ZMod 622300) ^ 2048 = ((202000 : ZMod 622300) ^ 1024) ^ 2 := by
        rw [show 2048 = 1024 * 2 by norm_num, pow_mul]
      _ = (117300 : ZMod 622300) ^ 2 := by rw [h10]
      _ = 237000 := by
        apply zmod_pow_eq
        norm_num
  have h12 : (202000 : ZMod 622300) ^ 4096 = 202000 := by
    calc
      (202000 : ZMod 622300) ^ 4096 = ((202000 : ZMod 622300) ^ 2048) ^ 2 := by
        rw [show 4096 = 2048 * 2 by norm_num, pow_mul]
      _ = (237000 : ZMod 622300) ^ 2 := by rw [h11]
      _ = 202000 := by
        apply zmod_pow_eq
        norm_num
  have h13 : (202000 : ZMod 622300) ^ 8192 = 411300 := by
    calc
      (202000 : ZMod 622300) ^ 8192 = ((202000 : ZMod 622300) ^ 4096) ^ 2 := by
        rw [show 8192 = 4096 * 2 by norm_num, pow_mul]
      _ = (202000 : ZMod 622300) ^ 2 := by rw [h12]
      _ = 411300 := by
        apply zmod_pow_eq
        norm_num
  have h14 : (202000 : ZMod 622300) ^ 16384 = 413400 := by
    calc
      (202000 : ZMod 622300) ^ 16384 = ((202000 : ZMod 622300) ^ 8192) ^ 2 := by
        rw [show 16384 = 8192 * 2 by norm_num, pow_mul]
      _ = (411300 : ZMod 622300) ^ 2 := by rw [h13]
      _ = 413400 := by
        apply zmod_pow_eq
        norm_num
  have h15 : (202000 : ZMod 622300) ^ 32768 = 422500 := by
    calc
      (202000 : ZMod 622300) ^ 32768 = ((202000 : ZMod 622300) ^ 16384) ^ 2 := by
        rw [show 32768 = 16384 * 2 by norm_num, pow_mul]
      _ = (413400 : ZMod 622300) ^ 2 := by rw [h14]
      _ = 422500 := by
        apply zmod_pow_eq
        norm_num
  have h16 : (202000 : ZMod 622300) ^ 65536 = 117300 := by
    calc
      (202000 : ZMod 622300) ^ 65536 = ((202000 : ZMod 622300) ^ 32768) ^ 2 := by
        rw [show 65536 = 32768 * 2 by norm_num, pow_mul]
      _ = (422500 : ZMod 622300) ^ 2 := by rw [h15]
      _ = 117300 := by
        apply zmod_pow_eq
        norm_num
  calc
    (202000 : ZMod 622300) ^ 102007
        = (202000 : ZMod 622300) ^ (1 + 2 + 4 + 16 + 32 + 64 + 512 + 1024 + 2048 + 32768 + 65536) := by norm_num
    _ = (202000 : ZMod 622300) ^ 1 * (202000 : ZMod 622300) ^ 2 *
          (202000 : ZMod 622300) ^ 4 * (202000 : ZMod 622300) ^ 16 *
          (202000 : ZMod 622300) ^ 32 * (202000 : ZMod 622300) ^ 64 *
          (202000 : ZMod 622300) ^ 512 * (202000 : ZMod 622300) ^ 1024 *
          (202000 : ZMod 622300) ^ 2048 * (202000 : ZMod 622300) ^ 32768 *
          (202000 : ZMod 622300) ^ 65536 := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    _ = 202000 * 411300 * 413400 * 117300 * 237000 * 202000 * 422500 * 117300 * 237000 * 422500 * 117300 := by
        rw [h0, h1, h2, h4, h5, h6, h9, h10, h11, h15, h16]
    _ = 86500 := by
        change ((202000 * 411300 * 413400 * 117300 * 237000 * 202000 * 422500 * 117300 * 237000 * 422500 * 117300 : ℕ) : ZMod 622300) = ((86500 : ℕ) : ZMod 622300)
        rw [ZMod.natCast_eq_natCast_iff']

lemma final_pow_mod : (113317 : ZMod 622301) ^ 86500 = 151627 := by
  have h0 : (113317 : ZMod 622301) ^ 1 = 113317 := by norm_num
  have h1 : (113317 : ZMod 622301) ^ 2 = 183655 := by
    apply zmod_pow_eq
    norm_num
  have h2 : (113317 : ZMod 622301) ^ 4 = 444825 := by
    calc
      (113317 : ZMod 622301) ^ 4 = ((113317 : ZMod 622301) ^ 2) ^ 2 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul]
      _ = (183655 : ZMod 622301) ^ 2 := by rw [h1]
      _ = 444825 := by
        apply zmod_pow_eq
        norm_num
  have h3 : (113317 : ZMod 622301) ^ 8 = 587762 := by
    calc
      (113317 : ZMod 622301) ^ 8 = ((113317 : ZMod 622301) ^ 4) ^ 2 := by
        rw [show 8 = 4 * 2 by norm_num, pow_mul]
      _ = (444825 : ZMod 622301) ^ 2 := by rw [h2]
      _ = 587762 := by
        apply zmod_pow_eq
        norm_num
  have h4 : (113317 : ZMod 622301) ^ 16 = 613805 := by
    calc
      (113317 : ZMod 622301) ^ 16 = ((113317 : ZMod 622301) ^ 8) ^ 2 := by
        rw [show 16 = 8 * 2 by norm_num, pow_mul]
      _ = (587762 : ZMod 622301) ^ 2 := by rw [h3]
      _ = 613805 := by
        apply zmod_pow_eq
        norm_num
  have h5 : (113317 : ZMod 622301) ^ 32 = 617401 := by
    calc
      (113317 : ZMod 622301) ^ 32 = ((113317 : ZMod 622301) ^ 16) ^ 2 := by
        rw [show 32 = 16 * 2 by norm_num, pow_mul]
      _ = (613805 : ZMod 622301) ^ 2 := by rw [h4]
      _ = 617401 := by
        apply zmod_pow_eq
        norm_num
  have h6 : (113317 : ZMod 622301) ^ 64 = 362562 := by
    calc
      (113317 : ZMod 622301) ^ 64 = ((113317 : ZMod 622301) ^ 32) ^ 2 := by
        rw [show 64 = 32 * 2 by norm_num, pow_mul]
      _ = (617401 : ZMod 622301) ^ 2 := by rw [h5]
      _ = 362562 := by
        apply zmod_pow_eq
        norm_num
  have h7 : (113317 : ZMod 622301) ^ 128 = 74410 := by
    calc
      (113317 : ZMod 622301) ^ 128 = ((113317 : ZMod 622301) ^ 64) ^ 2 := by
        rw [show 128 = 64 * 2 by norm_num, pow_mul]
      _ = (362562 : ZMod 622301) ^ 2 := by rw [h6]
      _ = 74410 := by
        apply zmod_pow_eq
        norm_num
  have h8 : (113317 : ZMod 622301) ^ 256 = 236103 := by
    calc
      (113317 : ZMod 622301) ^ 256 = ((113317 : ZMod 622301) ^ 128) ^ 2 := by
        rw [show 256 = 128 * 2 by norm_num, pow_mul]
      _ = (74410 : ZMod 622301) ^ 2 := by rw [h7]
      _ = 236103 := by
        apply zmod_pow_eq
        norm_num
  have h9 : (113317 : ZMod 622301) ^ 512 = 147631 := by
    calc
      (113317 : ZMod 622301) ^ 512 = ((113317 : ZMod 622301) ^ 256) ^ 2 := by
        rw [show 512 = 256 * 2 by norm_num, pow_mul]
      _ = (236103 : ZMod 622301) ^ 2 := by rw [h8]
      _ = 147631 := by
        apply zmod_pow_eq
        norm_num
  have h10 : (113317 : ZMod 622301) ^ 1024 = 64238 := by
    calc
      (113317 : ZMod 622301) ^ 1024 = ((113317 : ZMod 622301) ^ 512) ^ 2 := by
        rw [show 1024 = 512 * 2 by norm_num, pow_mul]
      _ = (147631 : ZMod 622301) ^ 2 := by rw [h9]
      _ = 64238 := by
        apply zmod_pow_eq
        norm_num
  have h11 : (113317 : ZMod 622301) ^ 2048 = 42713 := by
    calc
      (113317 : ZMod 622301) ^ 2048 = ((113317 : ZMod 622301) ^ 1024) ^ 2 := by
        rw [show 2048 = 1024 * 2 by norm_num, pow_mul]
      _ = (64238 : ZMod 622301) ^ 2 := by rw [h10]
      _ = 42713 := by
        apply zmod_pow_eq
        norm_num
  have h12 : (113317 : ZMod 622301) ^ 4096 = 436138 := by
    calc
      (113317 : ZMod 622301) ^ 4096 = ((113317 : ZMod 622301) ^ 2048) ^ 2 := by
        rw [show 4096 = 2048 * 2 by norm_num, pow_mul]
      _ = (42713 : ZMod 622301) ^ 2 := by rw [h11]
      _ = 436138 := by
        apply zmod_pow_eq
        norm_num
  have h13 : (113317 : ZMod 622301) ^ 8192 = 97578 := by
    calc
      (113317 : ZMod 622301) ^ 8192 = ((113317 : ZMod 622301) ^ 4096) ^ 2 := by
        rw [show 8192 = 4096 * 2 by norm_num, pow_mul]
      _ = (436138 : ZMod 622301) ^ 2 := by rw [h12]
      _ = 97578 := by
        apply zmod_pow_eq
        norm_num
  have h14 : (113317 : ZMod 622301) ^ 16384 = 260784 := by
    calc
      (113317 : ZMod 622301) ^ 16384 = ((113317 : ZMod 622301) ^ 8192) ^ 2 := by
        rw [show 16384 = 8192 * 2 by norm_num, pow_mul]
      _ = (97578 : ZMod 622301) ^ 2 := by rw [h13]
      _ = 260784 := by
        apply zmod_pow_eq
        norm_num
  have h15 : (113317 : ZMod 622301) ^ 32768 = 129871 := by
    calc
      (113317 : ZMod 622301) ^ 32768 = ((113317 : ZMod 622301) ^ 16384) ^ 2 := by
        rw [show 32768 = 16384 * 2 by norm_num, pow_mul]
      _ = (260784 : ZMod 622301) ^ 2 := by rw [h14]
      _ = 129871 := by
        apply zmod_pow_eq
        norm_num
  have h16 : (113317 : ZMod 622301) ^ 65536 = 252638 := by
    calc
      (113317 : ZMod 622301) ^ 65536 = ((113317 : ZMod 622301) ^ 32768) ^ 2 := by
        rw [show 65536 = 32768 * 2 by norm_num, pow_mul]
      _ = (129871 : ZMod 622301) ^ 2 := by rw [h15]
      _ = 252638 := by
        apply zmod_pow_eq
        norm_num
  calc
    (113317 : ZMod 622301) ^ 86500
        = (113317 : ZMod 622301) ^ (4 + 32 + 64 + 128 + 256 + 4096 + 16384 + 65536) := by norm_num
    _ = (113317 : ZMod 622301) ^ 4 * (113317 : ZMod 622301) ^ 32 *
          (113317 : ZMod 622301) ^ 64 * (113317 : ZMod 622301) ^ 128 *
          (113317 : ZMod 622301) ^ 256 * (113317 : ZMod 622301) ^ 4096 *
          (113317 : ZMod 622301) ^ 16384 * (113317 : ZMod 622301) ^ 65536 := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    _ = 444825 * 617401 * 362562 * 74410 * 236103 * 436138 * 260784 * 252638 := by
        rw [h2, h5, h6, h7, h8, h12, h14, h16]
    _ = 151627 := by
        change ((444825 * 617401 * 362562 * 74410 * 236103 * 436138 * 260784 * 252638 : ℕ) : ZMod 622301) = ((151627 : ℕ) : ZMod 622301)
        rw [ZMod.natCast_eq_natCast_iff']

end OMA.S_mo_23916

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have hexp : (202000 : ZMod 622300) ^ 102007 = 86500 := exp_mod
  have hmod : (202000 ^ 102007) % (622301 - 1) = 86500 := by
    have hcast : ((202000 ^ 102007 : ℕ) : ZMod 622300) = 86500 := by
      rw [Nat.cast_pow]
      exact hexp
    rw [show 622301 - 1 = 622300 by norm_num]
    exact (ZMod.natCast_eq_natCast_iff' (202000 ^ 102007) 86500 622300).mp hcast
  have hfinal : (113317 : ZMod 622301) ^ 86500 = 151627 := final_pow_mod
  have hfermat : (113317 : ZMod 622301) ^ (622301 - 1) = 1 := by
    haveI : Fact (Nat.Prime 622301) := ⟨by norm_num⟩
    have ha : (113317 : ZMod 622301) ≠ 0 := by
      intro h
      change ((113317 : ℕ) : ZMod 622301) = 0 at h
      rw [ZMod.natCast_eq_zero_iff] at h
      norm_num at h
    exact ZMod.pow_card_sub_one_eq_one ha
  have hcalc : (113317 : ZMod 622301) ^ (202000 ^ 102007) = 151627 := by
    calc
      (113317 : ZMod 622301) ^ (202000 ^ 102007)
          = (113317 : ZMod 622301) ^ ((202000 ^ 102007) % (622301 - 1)) :=
            pow_eq_pow_mod (202000 ^ 102007) hfermat
      _ = (113317 : ZMod 622301) ^ 86500 := by rw [hmod]
      _ = 151627 := hfinal
  change 113317 ^ (202000 ^ 102007) % 622301 = 151627 % 622301
  rw [← ZMod.natCast_eq_natCast_iff']
  rw [Nat.cast_pow]
  exact hcalc
