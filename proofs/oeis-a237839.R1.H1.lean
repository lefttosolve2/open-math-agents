import OMAReductions.R_oeis_a237839_R1

-- Step oeis-a237839.R1.H1: hypothesis H1 of reduction oeis-a237839.R1
-- Credit: @pankajarm (maha1).

open OMA.S_oeis_a237839

private def oddPrimes5 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def noSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => (Nat.blt n (p * p) || !(n % p == 0)) && noSmallDiv n ps

private lemma noSmallDiv_spec (n : ℕ) (L : List ℕ) (h : noSmallDiv n L = true) :
    ∀ p ∈ L, n < p * p ∨ n % p ≠ 0 := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [noSmallDiv, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Nat.blt_eq, beq_eq_false_iff_ne] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact h.1
    · exact ih h.2 q hq'

private lemma oddPrime5_mem :
    ∀ p : Fin 81, p.val.Prime → 5 ≤ p.val → p.val ∈ oddPrimes5 := by decide

private lemma prime_of_noSmallDiv {n : ℕ} (hn : n ≤ 6450) (h5 : 5 ≤ n)
    (hm2 : n % 2 ≠ 0) (hm3 : n % 3 ≠ 0) (h : noSmallDiv n oddPrimes5 = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp2 : p ≠ 2 := fun h2 => hm2 (Nat.mod_eq_zero_of_dvd (h2 ▸ hdvd))
  have hp3 : p ≠ 3 := fun h3 => hm3 (Nat.mod_eq_zero_of_dvd (h3 ▸ hdvd))
  have hp4 : p ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hp81 : p < 81 := by nlinarith
  have hmem : p ∈ oddPrimes5 := oddPrime5_mem ⟨p, hp81⟩ hp hp5
  rcases noSmallDiv_spec n oddPrimes5 h p hmem with hgt | hne
  · nlinarith
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private def checkCertItem (m c : ℕ) : Bool :=
  if c == 0 then
    noSmallDiv (6 * m + 5) oddPrimes5 && noSmallDiv (6 * m + 7) oddPrimes5
  else if c % 2 == 0 then
    let d := c / 2
    Nat.ble 2 d && Nat.blt d (6 * m + 5) && ((6 * m + 5) % d == 0)
  else
    let d := c / 2
    Nat.ble 2 d && Nat.blt d (6 * m + 7) && ((6 * m + 7) % d == 0)

private lemma not_prime_of_factor {n d : ℕ} (hd2 : 2 ≤ d) (hdlt : d < n) (hmod : n % d = 0) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private lemma checkCertItem_spec {m c : ℕ} (hm : m < 1074) (h : checkCertItem m c = true) :
    ((6 * m + 5).Prime ∧ (6 * m + 7).Prime) ↔ c = 0 := by
  unfold checkCertItem at h
  by_cases hc0 : c = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    exact ⟨fun _ => rfl, fun _ => ⟨
      prime_of_noSmallDiv (by omega) (by omega) (by omega) (by omega) h.1,
      prime_of_noSmallDiv (by omega) (by omega) (by omega) (by omega) h.2⟩⟩
  · have hbeq : (c == 0) = false := beq_false_of_ne hc0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    constructor
    · rintro ⟨hp, hq⟩
      exfalso
      by_cases hev : (c % 2 == 0) = true
      · simp only [hev, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
          beq_iff_eq] at h
        exact not_prime_of_factor h.1.1 h.1.2 h.2 hp
      · simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
          beq_iff_eq] at h
        exact not_prime_of_factor h.1.1 h.1.2 h.2 hq
    · intro h0; exact absurd h0 hc0

private def checkChunk : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | m, c :: cs, ts =>
    if c == 0 then
      match ts with
      | t :: ts' => (t == m) && checkCertItem m 0 && checkChunk (m + 1) cs ts'
      | [] => false
    else
      checkCertItem m c && checkChunk (m + 1) cs ts

private lemma checkChunk_spec (base : ℕ) (cs ts : List ℕ)
    (hbd : base + cs.length ≤ 1074) (h : checkChunk base cs ts = true) :
    (∀ m ∈ ts, base ≤ m ∧ m < base + cs.length) ∧ ts.Nodup ∧
    (∀ m, base ≤ m → m < base + cs.length →
      (((6 * m + 5).Prime ∧ (6 * m + 7).Prime) ↔ m ∈ ts)) := by
  induction cs generalizing base ts with
  | nil =>
    cases ts with
    | nil => exact ⟨by simp, List.nodup_nil, fun m h1 h2 => by simp at h2; omega⟩
    | cons _ _ => simp [checkChunk] at h
  | cons c cs ih =>
    simp only [List.length_cons] at hbd ⊢
    simp only [checkChunk] at h
    by_cases hc0 : (c == 0) = true
    · simp only [hc0, ↓reduceIte] at h
      cases ts with
      | nil => cases h
      | cons t ts' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hteq, hitem⟩, hrest⟩ := h
        subst t
        obtain ⟨hRbd, hRnd, hRiff⟩ := ih (base + 1) ts' (by omega) hrest
        have hnotmem : base ∉ ts' := fun hm => by have := hRbd base hm; omega
        refine ⟨?_, List.nodup_cons.mpr ⟨hnotmem, hRnd⟩, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · have := hRbd m hm'; omega
        · intro m hm1 hm2
          by_cases heq : m = base
          · subst heq
            have hpq := (checkCertItem_spec (by omega) hitem).mpr rfl
            simp [hpq]
          · rw [List.mem_cons]
            constructor
            · intro hpq; exact Or.inr ((hRiff m (by omega) (by omega)).mp hpq)
            · rintro (rfl | hm')
              · exact (heq rfl).elim
              · exact (hRiff m (by omega) (by omega)).mpr hm'
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨hitem, hrest⟩ := h
      obtain ⟨hRbd, hRnd, hRiff⟩ := ih (base + 1) ts (by omega) hrest
      have hcne : c ≠ 0 := fun h0 => hc0 (beq_iff_eq.mpr h0)
      refine ⟨fun m hm => by have := hRbd m hm; omega, hRnd, fun m hm1 hm2 => ?_⟩
      by_cases heq : m = base
      · subst heq
        constructor
        · intro hpq; exact absurd ((checkCertItem_spec (by omega) hitem).mp hpq) hcne
        · intro hm; have := hRbd m hm; omega
      · exact hRiff m (by omega) (by omega)

private def checkAllChunks : ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | pos, (cs, ts) :: rest =>
    checkChunk pos cs ts && checkAllChunks (pos + cs.length) rest

private lemma checkAllChunks_spec (pos : ℕ) (chunks : List (List ℕ × List ℕ))
    (hbd : pos + (chunks.map (fun p => p.1.length)).sum ≤ 1074)
    (h : checkAllChunks pos chunks = true) :
    let ts := (chunks.map Prod.snd).flatten
    let tot := (chunks.map (fun p => p.1.length)).sum
    (∀ m ∈ ts, pos ≤ m ∧ m < pos + tot) ∧ ts.Nodup ∧
    (∀ m, pos ≤ m → m < pos + tot →
      (((6 * m + 5).Prime ∧ (6 * m + 7).Prime) ↔ m ∈ ts)) := by
  induction chunks generalizing pos with
  | nil =>
    exact ⟨by simp, List.nodup_nil, fun m h1 h2 => by simp at h2; omega⟩
  | cons ch rest ih =>
    rcases ch with ⟨cs, ts⟩
    simp only [List.map_cons, List.sum_cons] at hbd
    simp only [checkAllChunks, Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hCbd, hCnd, hCiff⟩ := checkChunk_spec pos cs ts (by omega) hc
    obtain ⟨hRbd, hRnd, hRiff⟩ := ih (pos + cs.length) (by omega) hrest
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · have := hCbd m hm; omega
      · have := hRbd m hm; omega
    · rw [List.nodup_append]
      refine ⟨hCnd, hRnd, fun a ha b hb heq => ?_⟩
      subst heq
      have h1 := hCbd a ha
      have h2 := hRbd a hb
      omega
    · intro m hm1 hm2
      rw [List.mem_append]
      by_cases hlt : m < pos + cs.length
      · constructor
        · intro hpq; exact Or.inl ((hCiff m hm1 hlt).mp hpq)
        · rintro (hm | hm)
          · exact (hCiff m hm1 hlt).mpr hm
          · have := hRbd m hm; omega
      · constructor
        · intro hpq; exact Or.inr ((hRiff m (by omega) (by omega)).mp hpq)
        · rintro (hm | hm)
          · have := hCbd m hm; omega
          · exact (hRiff m (by omega) (by omega)).mpr hm

private def certChunks : List (List ℕ × List ℕ) := [
  ([0, 0, 0, 11, 0, 10, 0, 15, 11, 0, 10, 0, 14, 11, 15, 10, 0, 0, 11, 14, 10, 15, 0, 22, 0, 10, 14, 27, 11, 0, 10, 0, 0, 14, 22, 10, 26, 0, 11, 0, 10, 23, 15, 11, 0, 10, 0, 14, 11, 26, 10, 0, 23, 34, 14, 10, 22, 0, 11, 39], [0, 1, 2, 4, 6, 9, 11, 16, 17, 22, 24, 29, 31, 32, 37, 39, 44, 46, 51, 57]),
  ([10, 14, 26, 11, 35, 10, 27, 22, 14, 0, 10, 0, 38, 11, 23, 10, 0, 15, 22, 27, 10, 35, 14, 11, 15, 10, 0, 34, 26, 14, 10, 38, 27, 11, 0, 10, 14, 39, 11, 0, 10, 26, 0, 14, 34, 10, 0, 23, 11, 0, 10, 22, 15, 11, 26, 10, 39, 14, 46, 15], [69, 71, 76, 86, 94, 99, 102, 106, 109]),
  ([10, 34, 22, 11, 14, 10, 15, 26, 11, 38, 10, 14, 35, 22, 0, 10, 0, 0, 14, 59, 10, 46, 0, 11, 22, 10, 0, 15, 38, 58, 10, 23, 14, 26, 15, 10, 47, 27, 11, 14, 10, 15, 23, 11, 46, 10, 14, 38, 11, 0, 10, 0, 34, 14, 0, 10, 0, 22, 58, 26], [134, 136, 137, 142, 146, 169, 171, 174, 176]),
  ([10, 0, 15, 11, 23, 10, 38, 14, 22, 34, 10, 0, 26, 11, 14, 10, 15, 59, 11, 22, 10, 14, 47, 11, 0, 10, 34, 58, 14, 27, 10, 62, 0, 11, 0, 10, 0, 15, 26, 0, 10, 22, 14, 34, 38, 10, 59, 75, 11, 14, 10, 26, 22, 46, 35, 10, 14, 0, 11, 23], [181, 191, 204, 212, 214, 216, 219, 237]),
  ([10, 0, 62, 14, 26, 10, 0, 0, 11, 39, 10, 35, 74, 11, 22, 10, 46, 14, 11, 15, 10, 23, 38, 11, 14, 10, 15, 0, 11, 0, 10, 14, 23, 62, 34, 10, 22, 0, 14, 46, 10, 38, 0, 26, 59, 10, 0, 22, 11, 74, 10, 34, 14, 82, 58, 10, 26, 0, 22, 14], [241, 246, 247, 267, 269, 277, 282, 286, 297]),
  ([10, 15, 46, 11, 62, 10, 14, 87, 34, 22, 10, 0, 0, 14, 63, 10, 23, 47, 11, 38, 10, 0, 26, 58, 0, 10, 74, 14, 11, 15, 10, 22, 0, 11, 14, 10, 86, 0, 38, 27, 10, 14, 22, 11, 39, 10, 0, 0, 14, 23, 10, 0, 58, 22, 0, 10, 0, 38, 11, 34], [311, 312, 321, 324, 332, 337, 346, 347, 351, 354, 356]),
  ([10, 26, 14, 74, 22, 10, 62, 95, 11, 14, 10, 46, 0, 11, 26, 10, 14, 0, 11, 86, 10, 58, 23, 14, 0, 10, 22, 26, 11, 0, 10, 27, 15, 34, 46, 10, 0, 14, 11, 15, 10, 39, 83, 11, 14, 10, 15, 63, 22, 47, 10, 14, 75, 26, 38, 10, 82, 46, 14, 22], [372, 377, 384, 389, 396]),
  ([10, 35, 86, 11, 0, 10, 26, 34, 62, 59, 10, 0, 14, 38, 15, 10, 87, 74, 11, 14, 10, 22, 0, 11, 34, 10, 14, 0, 11, 75, 10, 0, 22, 14, 0, 10, 27, 82, 11, 62, 10, 34, 15, 22, 0, 10, 0, 14, 58, 15, 10, 38, 35, 11, 14, 10, 15, 94, 26, 87], [424, 431, 442, 447, 451, 454, 464, 466]),
  ([10, 14, 27, 11, 83, 10, 46, 59, 14, 35, 10, 26, 23, 11, 0, 10, 22, 58, 82, 0, 10, 47, 14, 11, 26, 10, 35, 22, 86, 14, 10, 74, 34, 11, 23, 10, 14, 26, 22, 0, 10, 62, 87, 14, 94, 10, 58, 0, 38, 22, 10, 63, 46, 11, 27, 10, 23, 14, 106, 82], [494, 499, 519, 527]),
  ([10, 0, 0, 26, 14, 10, 34, 38, 74, 0, 10, 14, 62, 11, 0, 10, 26, 35, 14, 0, 10, 0, 22, 34, 0, 10, 38, 15, 11, 26, 10, 94, 14, 22, 15, 10, 0, 0, 46, 14, 10, 15, 26, 62, 22, 10, 14, 0, 11, 0, 10, 106, 0, 14, 86, 10, 0, 34, 11, 118], [541, 542, 549, 554, 559, 561, 564, 576, 577, 587, 589, 592, 596]),
  ([10, 46, 15, 11, 38, 10, 22, 14, 26, 15, 10, 0, 27, 58, 14, 10, 15, 22, 94, 123, 10, 14, 74, 38, 46, 10, 107, 0, 14, 39, 10, 34, 59, 11, 26, 10, 0, 86, 11, 22, 10, 0, 14, 11, 106, 10, 23, 26, 34, 14, 10, 15, 0, 11, 0, 10, 14, 23, 118, 74], [611, 627, 636, 641, 652, 654]),
  ([10, 22, 82, 14, 27, 10, 0, 39, 11, 0, 10, 58, 22, 26, 0, 10, 62, 14, 11, 15, 10, 0, 34, 22, 14, 10, 26, 0, 11, 83, 10, 14, 0, 46, 22, 10, 74, 106, 14, 26, 10, 23, 0, 82, 0, 10, 0, 62, 11, 0, 10, 0, 14, 11, 15, 10, 22, 118, 38, 14], [666, 669, 674, 681, 687, 692, 702, 704, 706, 709, 711]),
  ([10, 122, 0, 86, 39, 10, 14, 22, 11, 58, 10, 47, 107, 14, 23, 10, 0, 38, 22, 46, 10, 123, 15, 11, 82, 10, 0, 14, 11, 22, 10, 26, 0, 11, 14, 10, 38, 0, 58, 94, 10, 14, 46, 11, 26, 10, 86, 34, 14, 62, 10, 22, 0, 11, 0, 10, 118, 26, 11, 63], [722, 736, 746, 752, 757, 772, 774]),
  ([10, 27, 14, 11, 34, 10, 0, 58, 11, 14, 10, 15, 134, 22, 38, 10, 14, 0, 11, 0, 10, 34, 123, 14, 22, 10, 94, 74, 46, 86, 10, 23, 15, 38, 135, 10, 26, 14, 34, 15, 10, 0, 23, 11, 14, 10, 22, 0, 11, 26, 10, 14, 38, 11, 0, 10, 0, 22, 14, 143], [786, 797, 799, 821, 827, 834, 836]),
  ([10, 63, 26, 122, 74, 10, 27, 15, 22, 0, 10, 38, 14, 94, 46, 10, 106, 39, 11, 14, 10, 15, 62, 142, 59, 10, 14, 82, 26, 34, 10, 0, 27, 14, 58, 10, 39, 46, 11, 0, 10, 22, 15, 11, 95, 10, 34, 14, 11, 38, 10, 107, 22, 62, 14, 10, 15, 35, 11, 23], [849, 871, 879]),
  ([10, 14, 0, 22, 122, 10, 0, 26, 14, 106, 10, 27, 0, 11, 22, 10, 0, 15, 74, 0, 10, 23, 14, 46, 62, 10, 134, 38, 11, 14, 10, 15, 58, 26, 142, 10, 14, 34, 86, 0, 10, 0, 0, 14, 107, 10, 26, 22, 11, 82, 10, 59, 15, 118, 34, 10, 0, 14, 22, 26], [902, 906, 912, 916, 919, 939, 941, 942, 956]),
  ([10, 58, 106, 11, 14, 10, 15, 75, 11, 22, 10, 14, 26, 11, 0, 10, 23, 0, 14, 0, 10, 86, 35, 11, 38, 10, 62, 15, 34, 27, 10, 22, 14, 134, 94, 10, 63, 107, 26, 14, 10, 15, 22, 38, 75, 10, 14, 47, 11, 146, 10, 26, 118, 14, 0, 10, 35, 62, 11, 58], [974, 977, 979, 1014]),
  ([10, 0, 34, 11, 22, 10, 122, 14, 11, 74, 10, 82, 0, 11, 14, 10, 15, 26, 46, 34, 10, 14, 23, 11, 0, 10, 22, 39, 14, 0, 10, 119, 143, 11, 27, 10, 34, 22, 11, 0, 10, 46, 14, 26, 15, 10, 74, 86, 22, 14, 10, 118, 82, 34], [1021, 1032, 1044, 1049, 1059])
]

private lemma certChunks_len : (certChunks.map (fun p => p.1.length)).sum = 1074 := by decide

private lemma certChunks_ok : checkAllChunks 0 certChunks = true := by decide

private def twinPrimes149 : List ℕ :=
  3 :: ((certChunks.map Prod.snd).flatten.map (fun m => 6 * m + 5))

private lemma twin_prime_mod6 {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) :
    p = 3 ∨ p % 6 = 5 := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases h2 : p = 2
  · subst h2; exact absurd hq (by decide)
  by_cases h3 : p = 3
  · exact Or.inl h3
  right
  have hm2 : p % 2 = 1 := by
    have hd : ¬ 2 ∣ p := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    omega
  have hm3 : p % 3 ≠ 0 := fun h =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hq3 : (p + 2) % 3 ≠ 0 := fun h => by
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp3ne1 : p % 3 ≠ 1 := fun h1 => hq3 (by omega)
  have hp3 : p % 3 = 2 := by omega
  omega

private def twinCount (x : ℕ) : ℕ :=
  (twinPrimes149.filter (fun p => Nat.ble p x)).length

private lemma T_eq_twinCount {x : ℕ} (hx : x ≤ 6448) : T x = twinCount x := by
  have hspec := checkAllChunks_spec 0 certChunks (by rw [certChunks_len]) certChunks_ok
  rw [certChunks_len] at hspec
  obtain ⟨hbd, hnd, hiff⟩ := hspec
  have hnd149 : twinPrimes149.Nodup := by
    unfold twinPrimes149
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h3
      obtain ⟨m, _, hm⟩ := List.mem_map.mp h3
      omega
    · exact hnd.map fun a b hab => by omega
  unfold T twinCount
  have hndf : (twinPrimes149.filter (fun p => Nat.ble p x)).Nodup := hnd149.filter _
  rw [← List.toFinset_card_of_nodup hndf]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, Nat.ble_eq]
  constructor
  · rintro ⟨hlt, hp, hq⟩
    have hpx : p ≤ x := by omega
    refine ⟨?_, hpx⟩
    unfold twinPrimes149
    rcases twin_prime_mod6 hp hq with rfl | hmod
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p / 6, ?_, by omega⟩)
      have hm : p / 6 < 1074 := by omega
      have h5 : 6 * (p / 6) + 5 = p := by omega
      have h7 : 6 * (p / 6) + 7 = p + 2 := by omega
      exact (hiff (p / 6) (by omega) hm).mp ⟨h5.symm ▸ hp, h7.symm ▸ hq⟩
  · rintro ⟨hmem, hpx⟩
    refine ⟨by omega, ?_⟩
    unfold twinPrimes149 at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨by decide, by decide⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmem'
      have hmbd := hbd m hm
      exact (hiff m hmbd.1 hmbd.2).mpr hm

private def smallTwinPrimes : List ℕ :=
  [3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149]

private lemma smallTwinPrimes_ok :
    ∀ q ∈ smallTwinPrimes, q.Prime ∧ (q + 2).Prime := by
  intro q hq
  simp only [smallTwinPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide),
           prime_of_noSmallDiv (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def witnesses : List (ℕ × ℕ) :=
  [(3, 4), (3, 3), (2, 5), (2, 5), (2, 4), (4, 4), (3, 4), (1, 3), (1, 3), (1, 3), (1, 10),
   (1, 2), (1, 2), (2, 15), (2, 8), (2, 13), (2, 7), (7, 12), (11, 12), (6, 11), (6, 10),
   (10, 10), (10, 25), (9, 24), (5, 9), (1, 5), (1, 8), (1, 8), (1, 8), (1, 8), (1, 19), (1, 4),
   (1, 4), (1, 4), (1, 7), (1, 30), (1, 6), (6, 16), (6, 28), (6, 15), (6, 27), (26, 27),
   (3, 14), (3, 14), (3, 5), (3, 5), (5, 13), (5, 23), (5, 23), (5, 22), (12, 22), (21, 22),
   (21, 42), (21, 34), (20, 21), (11, 20), (4, 20), (4, 19), (4, 19), (4, 19), (4, 18), (4, 10),
   (4, 18), (4, 18), (17, 18), (2, 17), (2, 17), (2, 17), (2, 9), (2, 9), (2, 16), (16, 52),
   (16, 31), (15, 15), (15, 30), (15, 30), (3, 15), (3, 8), (3, 8), (3, 14), (3, 14), (3, 14),
   (3, 14), (3, 14), (3, 22), (3, 13), (13, 26), (13, 26), (7, 13), (7, 13), (7, 13), (25, 41),
   (12, 67), (12, 20), (12, 24), (12, 24), (12, 39), (12, 63), (12, 19), (23, 38), (62, 62)]

private def isGoodWitness (n k : ℕ) : Bool :=
  Nat.ble 1 k && Nat.ble k n && Nat.ble (k * n) 6448 &&
    smallTwinPrimes.elem (twinCount (k * n))

private def checkRow (n : ℕ) (w : ℕ × ℕ) : Bool :=
  isGoodWitness n w.1 &&
  ((n == 5) || (n == 9) || (n == 25) || (n == 77) || (n == 104) ||
    (Nat.blt w.1 w.2 && isGoodWitness n w.2))

private lemma all_witnesses_ok :
    (List.range 101).all (fun i => checkRow (i + 4) (witnesses.getD i (0, 0))) = true := by
  decide +kernel

private lemma mem_good_of_isGoodWitness {n k : ℕ} (h : isGoodWitness n k = true) :
    k ∈ (Finset.Icc 1 n).filter (fun k => (T (k * n)).Prime ∧ (T (k * n) + 2).Prime) := by
  simp only [isGoodWitness, Bool.and_eq_true, Nat.ble_eq, List.elem_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk1, hkn⟩, hprod⟩, hmem⟩ := h
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩
  rw [T_eq_twinCount hprod]
  exact smallTwinPrimes_ok _ hmem

theorem OMA.solution : OMA.R_oeis_a237839_R1.H1 := by
  intro n hlo hhi
  have hi : n - 4 < 101 := by omega
  have hrow : checkRow n (witnesses.getD (n - 4) (0, 0)) = true := by
    have hall := List.all_eq_true.mp all_witnesses_ok (n - 4) (List.mem_range.mpr hi)
    simpa [show n - 4 + 4 = n by omega] using hall
  set w := witnesses.getD (n - 4) (0, 0)
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hrow
  obtain ⟨hg1, hrest⟩ := hrow
  have hmem1 := mem_good_of_isGoodWitness hg1
  constructor
  · exact Finset.card_pos.mpr ⟨w.1, hmem1⟩
  · intro ha1
    rcases hrest with ((((rfl | rfl) | rfl) | rfl) | rfl) | ⟨hlt, hg2⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · exfalso
      have hmem2 := mem_good_of_isGoodWitness hg2
      have hsub : ({w.1, w.2} : Finset ℕ) ⊆
          (Finset.Icc 1 n).filter (fun k => (T (k * n)).Prime ∧ (T (k * n) + 2).Prime) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem1
        · exact hmem2
      have hcard : 2 ≤ a n := by
        unfold a
        have h2 : ({w.1, w.2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
        exact h2.symm.le.trans (Finset.card_le_card hsub)
      omega
