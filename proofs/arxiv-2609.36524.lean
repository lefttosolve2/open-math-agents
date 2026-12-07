import OMAStatements.S_arxiv_2609_36524

open Matrix

namespace OMA.P_arxiv_2609_36524

open OMA.S_arxiv_2609_36524

private lemma root_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    A.charpoly.IsRoot z ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  have hs : ∀ v : Fin n → ℂ, (Matrix.scalar (Fin n) z) *ᵥ v = z • v := fun v => by
    ext k; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (sub_eq_zero.1 (by rwa [Matrix.sub_mulVec, hs] at h)).symm⟩,
    fun ⟨v, hv, h⟩ => ⟨v, hv, by rw [Matrix.sub_mulVec, h, hs, sub_self]⟩⟩

private lemma sum_split {n : ℕ} (v : Fin n → ℂ) (i : Fin n) (c : ℂ) (h : ∀ k ≠ i, v k = c) :
    ∑ k, v k = v i + ((n : ℂ) - 1) * c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun k hk => h k (Finset.ne_of_mem_erase hk),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact i.elim0
  rw [Nat.cast_sub hn]; push_cast; ring

private lemma mulVec_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (r d : ℂ)
    (hA : ∀ k l, A k l = r + if k = i ∧ l = j then d else 0) (v : Fin n → ℂ) (k : Fin n) :
    (A *ᵥ v) k = r * ∑ l, v l + if k = i then d * v j else 0 := by
  simp only [Matrix.mulVec, dotProduct, hA, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; by_cases hk : k = i <;> simp [hk]

private lemma eig_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (r d : ℂ)
    (hA : ∀ k l, A k l = r + if k = i ∧ l = j then d else 0) (v : Fin n → ℂ) (hv : v ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (h : A *ᵥ v = z • v) :
    (i ≠ j → z ^ 2 - n * r * z - d * r = 0) ∧
    (i = j → z ^ 2 - (d + n * r) * z + ((n : ℂ) - 1) * r * d = 0) := by
  set S := ∑ l, v l with hS
  have hk : ∀ k, r * S + (if k = i then d * v j else 0) = z * v k := fun k => by
    rw [← mulVec_form A i j r d hA v k, h]; rfl
  have hoff : ∀ k ≠ i, v k = r * S / z := fun k hki => by
    have := hk k; rw [if_neg hki, add_zero] at this; rw [eq_div_iff hz]; linear_combination -this
  have hsum : S = v i + ((n : ℂ) - 1) * (r * S / z) := by rw [hS]; exact sum_split v i (r * S / z) hoff
  have hsum' : z * S = z * v i + ((n : ℂ) - 1) * (r * S) := by
    have h3 : z * (((n : ℂ) - 1) * (r * S / z)) = ((n : ℂ) - 1) * (r * S) := by field_simp
    linear_combination z * hsum + h3
  have hi := hk i; rw [if_pos rfl] at hi
  have hS0 : S ≠ 0 := fun h0 => hv <| funext fun k => by
    by_cases hki : k = i
    · subst hki; rw [h0, mul_zero, zero_div, mul_zero, add_zero] at hsum; exact hsum.symm
    · rw [hoff k hki, h0]; simp
  refine ⟨fun hij => ?_, fun hij => ?_⟩
  · rw [hoff j hij.symm] at hi
    have h2 : d * (r * S / z) * z = d * (r * S) := by field_simp
    have hi' : z * (r * S) + d * (r * S) = z * (z * v i) := by linear_combination z * hi - h2
    exact (mul_eq_zero.1 (by linear_combination z * hsum' - hi' : S * (z ^ 2 - n * r * z - d * r) = 0)).resolve_left hS0
  · rw [← hij] at hi
    exact (mul_eq_zero.1 (by linear_combination (z - d) * hsum' - z * hi : S * (z ^ 2 - (d + n * r) * z + ((n : ℂ) - 1) * r * d) = 0)).resolve_left hS0

private lemma eig_sup {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (r d : ℂ)
    (hr : r ≠ 0) (hA : ∀ k l, A k l = r + if k = i ∧ l = j then d else 0) (z : ℂ) (hz : z ≠ 0)
    (hq : (i ≠ j → z ^ 2 - n * r * z - d * r = 0) ∧
      (i = j → z ^ 2 - (d + n * r) * z + ((n : ℂ) - 1) * r * d = 0)) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin n, k0 ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩
  by_cases hij : i = j
  · have hq2 := hq.2 hij; subst hij
    have hzd : z - d ≠ 0 := fun h0 => by
      have e : z = d := by linear_combination h0
      rw [e] at hq2
      rcases mul_eq_zero.1 (by linear_combination -hq2 : r * d = 0) with h | h
      · exact hr h
      · exact hz (e.trans h)
    refine ⟨fun k => if k = i then r * z / (z - d) else r,
      fun h0 => hr (by simpa [hk0] using congrFun h0 k0), ?_⟩
    have hsum := sum_split (fun k => if k = i then r * z / (z - d) else r) i r fun k hk => by simp [hk]
    simp only [↓reduceIte] at hsum
    have hS : ∑ k, (if k = i then r * z / (z - d) else r) = z := by rw [hsum]; field_simp; linear_combination -hq2
    funext k; rw [mulVec_form A i i r d hA, hS]; simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte]
    by_cases hk : k = i
    · simp only [hk, ↓reduceIte]; field_simp; ring
    · simp only [hk, if_false]; ring
  · have hq1 := hq.1 hij
    refine ⟨fun k => if k = i then r * (z + d) / z else r,
      fun h0 => hr (by simpa [hk0] using congrFun h0 k0), ?_⟩
    have hsum := sum_split (fun k => if k = i then r * (z + d) / z else r) i r fun k hk => by simp [hk]
    simp only [↓reduceIte] at hsum
    have hS : ∑ k, (if k = i then r * (z + d) / z else r) = z := by rw [hsum]; field_simp; linear_combination -hq1
    funext k; rw [mulVec_form A i j r d hA, hS]; simp only [Pi.smul_apply, smul_eq_mul, if_neg (Ne.symm hij)]
    by_cases hk : k = i
    · simp only [hk, ↓reduceIte]; field_simp
    · simp only [hk, if_false]; ring

private lemma hA_of {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (r s : ℤ) (i j : Fin n)
    (hij : M i j = s) (hoth : ∀ k l, ¬(k = i ∧ l = j) → M k l = r) :
    ∀ k l, (M.map (Int.cast : ℤ → ℂ)) k l = (r : ℂ) + if k = i ∧ l = j then ((s : ℂ) - r) else 0 := fun k l => by
  rw [Matrix.map_apply]; by_cases h : k = i ∧ l = j
  · rw [if_pos h, h.1, h.2, hij]; ring
  · rw [if_neg h, hoth k l h]; ring

private theorem part1 (n : ℕ) (r s : ℤ) (hn : 2 ≤ n) (hr : r ≠ 0) :
    PSI n (Multiset.replicate (n ^ 2 - 1) r + {s}) ↔
      (IsSquare (((s : ℚ) / r - ((n : ℚ) - 1)) ^ 2 + 4 * ((n : ℚ) - 1)) ∧
        IsSquare (4 * ((s : ℚ) / r) + (n : ℚ) ^ 2 - 4)) := by
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have sq_iff : ∀ (D : ℚ) (Δ : ℤ), (Δ : ℚ) = (r : ℚ) ^ 2 * D → (IsSquare D ↔ IsSquare Δ) := fun D Δ h => by
    rw [← Rat.isSquare_intCast_iff, h]
    exact ⟨fun ⟨w, hw⟩ => ⟨r * w, by rw [hw]; ring⟩, fun ⟨u, hu⟩ => ⟨u / r, by field_simp; linear_combination hu⟩⟩
  set bd : ℤ := -(s + ((n : ℤ) - 1) * r) with hbd
  set cd : ℤ := ((n : ℤ) - 1) * (s - r) * r with hcd
  set bo : ℤ := -((n : ℤ) * r) with hbo
  set co : ℤ := (r - s) * r with hco
  rw [sq_iff _ (bd ^ 2 - 4 * cd) (by rw [hbd, hcd]; push_cast; field_simp; ring),
    sq_iff _ (bo ^ 2 - 4 * co) (by rw [hbo, hco]; push_cast; field_simp; ring)]
  constructor
  · intro hpsi
    have key : ∀ (i j : Fin n) (b c : ℤ), c ≠ 0 →
        (∀ z : ℂ, z ^ 2 + b * z + c = 0 →
          (i ≠ j → z ^ 2 - n * (r : ℂ) * z - ((s : ℂ) - r) * r = 0) ∧
          (i = j → z ^ 2 - (((s : ℂ) - r) + n * r) * z + ((n : ℂ) - 1) * r * ((s : ℂ) - r) = 0)) →
        IsSquare (b ^ 2 - 4 * c) := fun i j b c hc hq => by
      let Mx : Matrix (Fin n) (Fin n) ℤ := fun k l => if k = i ∧ l = j then s else r
      have hij : Mx i j = s := by simp [Mx]
      have hoth : ∀ k l, ¬(k = i ∧ l = j) → Mx k l = r := fun k l h => by simp [Mx, h]
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) b c)
      set z : ℂ := (-b + w) / (2 * 1)
      have hz : z ^ 2 + b * z + c = 0 := by
        have := (quadratic_eq_zero_iff one_ne_zero hw z).2 (Or.inl rfl); linear_combination this
      have hz0 : z ≠ 0 := fun h0 => hc (by rw [h0] at hz; simp at hz; exact_mod_cast hz)
      obtain ⟨v, hv, hev⟩ := eig_sup hn _ i j r ((s : ℂ) - r) hrc (hA_of Mx r s i j hij hoth) z hz0 (hq z hz)
      have hent : entries Mx = Multiset.replicate (n ^ 2 - 1) r + {s} := by
        unfold entries
        have hm : ((i, j) : Fin n × Fin n) ∈ (Finset.univ : Finset (Fin n × Fin n)).val := Finset.mem_univ _
        rw [← Multiset.cons_erase hm, Multiset.map_cons]
        have hnd := (Finset.univ : Finset (Fin n × Fin n)).nodup
        rw [Multiset.map_congr rfl (g := fun _ => r) fun p hp => hoth _ _ fun ⟨h1, h2⟩ => (hnd.mem_erase_iff.1 hp).1 (Prod.ext h1 h2),
          Multiset.map_const', Multiset.card_erase_of_mem hm, Finset.card_val, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          hij, ← Multiset.singleton_add, add_comm]
        congr 2; rw [sq]; rfl
      obtain ⟨k, hk⟩ := hpsi Mx hent z ((root_iff _ z).2 ⟨v, hv, hev⟩)
      rw [hk] at hz; have hkz : k ^ 2 + b * k + c = 0 := by exact_mod_cast hz
      exact ⟨2 * k + b, by linear_combination -4 * hkz⟩
    by_cases hsr : s = r
    · subst hsr; exact ⟨⟨n * s, by rw [hbd, hcd]; ring⟩, ⟨n * s, by rw [hbo, hco]; ring⟩⟩
    · have hn1 : (n : ℤ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : n ≠ 1))
      refine ⟨key ⟨0, by omega⟩ ⟨0, by omega⟩ bd cd (mul_ne_zero (mul_ne_zero hn1 (sub_ne_zero.2 hsr)) hr)
          fun z hz => ⟨fun h => absurd rfl h, fun _ => by rw [hbd, hcd] at hz; push_cast at hz; linear_combination hz⟩,
        key ⟨0, by omega⟩ ⟨1, by omega⟩ bo co (mul_ne_zero (sub_ne_zero.2 (Ne.symm hsr)) hr)
          fun z hz => ⟨fun _ => by rw [hbo, hco] at hz; push_cast at hz; linear_combination hz, fun h => absurd h (by simp [Fin.ext_iff])⟩⟩
  · rintro ⟨⟨md, hmd⟩, ⟨mo, hmo⟩⟩ M hM z hz
    have hstruct : ∃ i j : Fin n, M i j = s ∧ ∀ k l, ¬(k = i ∧ l = j) → M k l = r := by
      have hs : s ∈ entries M := by rw [hM]; simp
      obtain ⟨⟨i, j⟩, -, hp⟩ := Multiset.mem_map.1 hs
      refine ⟨i, j, hp, fun k l hkl => ?_⟩
      have hm : M k l ∈ entries M := Multiset.mem_map.2 ⟨(k, l), Finset.mem_univ _, rfl⟩
      rw [hM] at hm; simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hm
      rcases hm with ⟨-, h1⟩ | h1; · exact h1
      by_contra hne
      have hc := congrArg (Multiset.count s) hM
      rw [Multiset.count_add, Multiset.count_replicate, if_neg (fun e => hne (by rw [h1, e])), Multiset.count_singleton_self, zero_add] at hc
      unfold entries at hc; rw [Multiset.count_map] at hc
      have hsub : ({(i, j), (k, l)} : Finset (Fin n × Fin n)) ⊆ Finset.univ.filter fun a => s = M a.1 a.2 := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl; exact hp.symm; exact h1.symm
      have hne2 : ((i, j) : Fin n × Fin n) ≠ (k, l) := fun e => hkl ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne2] at this
      change (Multiset.filter (fun a : Fin n × Fin n => s = M a.1 a.2) Finset.univ.val).card ≥ 2 at this
      omega
    obtain ⟨i, j, hij, hoth⟩ := hstruct
    obtain ⟨v, hv, hev⟩ := (root_iff _ z).1 hz
    by_cases hz0 : z = 0; · exact ⟨0, by simp [hz0]⟩
    have int_root : ∀ b c m : ℤ, b ^ 2 - 4 * c = m ^ 2 → z ^ 2 + b * z + c = 0 → ∃ k : ℤ, z = k := fun b c m h hz' => by
      have hev : Even (m - b) := by
        by_contra ho; rw [Int.not_even_iff_odd] at ho
        have ho2 : Odd (m + b) := by rw [show m + b = (m - b) + 2 * b by ring]; exact ho.add_even (even_two_mul b)
        have hodd := ho.mul ho2; rw [show (m - b) * (m + b) = 2 * (-(2 * c)) by linear_combination -h] at hodd
        exact (Int.not_even_iff_odd.2 hodd) (even_two_mul _)
      obtain ⟨k, hk⟩ := hev
      have hd : discrim (1 : ℂ) b c = (m : ℂ) * m := by
        rw [discrim]; have := congrArg (Int.cast : ℤ → ℂ) h; push_cast at this; linear_combination this
      have hk' : (m : ℂ) - b = k + k := by exact_mod_cast hk
      rcases (quadratic_eq_zero_iff one_ne_zero hd z).1 (by linear_combination hz') with h1 | h1
      · exact ⟨k, by rw [h1]; linear_combination hk' / 2⟩
      · exact ⟨-(k + b), by rw [h1]; push_cast; linear_combination -hk' / 2⟩
    have hq := eig_sub _ i j r ((s : ℂ) - r) (hA_of M r s i j hij hoth) v hv z hz0 hev
    by_cases hij' : i = j
    · exact int_root bd cd md (by rw [hmd]; ring) (by have := hq.2 hij'; rw [hbd, hcd]; push_cast; linear_combination this)
    · exact int_root bo co mo (by rw [hmo]; ring) (by have := hq.1 hij'; rw [hbo, hco]; push_cast; linear_combination this)

private lemma main_proof : type_of% @OMA.S_arxiv_2609_36524.main := by
  refine ⟨part1, fun q ⟨m, hm⟩ hq5 r hr => ?_⟩
  subst hm
  have hsq : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
  have ht : 6 ≤ m ^ 2 + m := by nlinarith
  rw [show ((2 * m + 1) ^ 2 - 5) / 4 = m ^ 2 + m - 1 by rw [hsq]; omega]
  set N := m ^ 2 + m - 1 with hN
  have hNq : ((N : ℕ) : ℚ) = (m : ℚ) ^ 2 + m - 1 := by rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  refine (part1 N r _ (by omega) hr).2 ?_
  rw [show ((((N : ℤ) + 2) * r : ℤ) : ℚ) / r = (N : ℚ) + 2 by push_cast; field_simp, hNq]
  exact ⟨⟨2 * m + 1, by ring⟩, ⟨m ^ 2 + m + 1, by ring⟩⟩

end OMA.P_arxiv_2609_36524

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36524.main := OMA.P_arxiv_2609_36524.main_proof
