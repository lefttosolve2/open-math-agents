import OMAStatements.S_mo_343730

namespace OMA.S_mo_343730

/-! ### Part 1: Adjunction Lattice & Cubic Surface Picard Lattice -/

private theorem gram_det_int (d : Int) :
    d * (2 - d) - 1 * 1 = -((d - 1) * (d - 1)) := by
  have h1 : d * (2 - d) = 2 * d - d * d := by
    rw [Int.mul_sub, Int.mul_comm d 2]
  have h2 : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
    omega
  omega

private theorem prim_sq_int (d : Int) :
    d * ((-1) * (-1)) + ((-1) * d + d * (-1)) + (2 - d) * (d * d) =
      -(d * ((d - 1) * (d - 1))) := by
  have h1 : (2 - d) * (d * d) = 2 * (d * d) - d * (d * d) := Int.sub_mul 2 d (d * d)
  have h2 : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
    omega
  have h3 : d * ((d - 1) * (d - 1)) = d * (d * d) - 2 * (d * d) + d := by
    rw [h2, Int.mul_add, Int.mul_sub, Int.mul_one]
    have h4 : d * (2 * d) = 2 * (d * d) := by
      rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
    rw [h4]
  omega

private theorem line_lattice_nondeg (d a b : Int) (hd : d ≥ 2)
    (h0 : ∀ w : Int × Int, lineLatticePair d (a, b) w = 0) : a = 0 ∧ b = 0 := by
  have hh := h0 (1, 0)
  have hL := h0 (0, 1)
  dsimp only [lineLatticePair] at hh hL
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at hh hL
  have hb : b = -(d * a) := by omega
  have hmul : (d - 1) * (d - 1) * a = 0 := by
    have h1 : (2 - d) * (-(d * a)) = -(2 * (d * a)) + d * (d * a) := by
      rw [Int.sub_mul, Int.mul_neg, Int.mul_neg]
      omega
    have h2 : (d - 1) * (d - 1) * a = d * (d * a) - 2 * (d * a) + a := by
      have hsq : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
        omega
      rw [hsq, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc, Int.mul_assoc]
    rw [hb] at hL
    omega
  have hpos : (d - 1) * (d - 1) ≠ 0 := by
    have hdm1 : 0 < d - 1 := by omega
    have hgt : 0 < (d - 1) * (d - 1) := Int.mul_pos hdm1 hdm1
    omega
  have ha : a = 0 := by
    rcases Int.mul_eq_zero.mp hmul with h | h
    · exact absurd h hpos
    · exact h
  refine ⟨ha, ?_⟩
  rw [ha, Int.mul_zero] at hb
  exact hb

private theorem part1_cubic_lines :
    cubicPicPair cubicHyperplane cubicHyperplane = 3 ∧
    (∀ i : Fin 6,
      cubicPicPair cubicHyperplane (cubicLine i) = 1 ∧
      cubicPicPair (cubicLine i) (cubicLine i) = -1 ∧
      cubicPicPair cubicHyperplane (fun j => 3 * cubicLine i j - cubicHyperplane j) = 0 ∧
      cubicPicPair (fun j => 3 * cubicLine i j - cubicHyperplane j)
        (fun j => 3 * cubicLine i j - cubicHyperplane j) = -12) ∧
    (∀ i j : Fin 6, i ≠ j → cubicPicPair (cubicLine i) (cubicLine j) = 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | 4, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | 5, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  · intro ⟨n, hn⟩ ⟨m, hm⟩ hne
    match n, hn, m, hm with
    | 0, _, 0, _ => exact absurd rfl hne
    | 1, _, 1, _ => exact absurd rfl hne
    | 2, _, 2, _ => exact absurd rfl hne
    | 3, _, 3, _ => exact absurd rfl hne
    | 4, _, 4, _ => exact absurd rfl hne
    | 5, _, 5, _ => exact absurd rfl hne
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ => rfl

/-! ### Part 2: Griffiths Jacobian Ring Hilbert Series -/

private theorem sumNat_zero (f : Nat → Nat) :
    ∀ n : Nat, (∀ j, j < n → f j = 0) → sumNat f n = 0
  | 0, _ => rfl
  | n + 1, h => by
      dsimp only [sumNat]
      rw [sumNat_zero f n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private theorem sumNat_congr (f g : Nat → Nat) :
    ∀ n : Nat, (∀ j, j < n → f j = g j) → sumNat f n = sumNat g n
  | 0, _ => rfl
  | n + 1, h => by
      dsimp only [sumNat]
      rw [sumNat_congr f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private theorem sumNat_add (f g : Nat → Nat) :
    ∀ n : Nat, sumNat (fun j => f j + g j) n = sumNat f n + sumNat g n
  | 0 => rfl
  | n + 1 => by
      dsimp only [sumNat]
      rw [sumNat_add f g n]
      omega

private theorem sumNat_swap (f : Nat → Nat → Nat) (n : Nat) :
    ∀ m : Nat, sumNat (fun i => sumNat (fun j => f i j) n) m =
      sumNat (fun j => sumNat (fun i => f i j) m) n
  | 0 => (sumNat_zero _ n (fun _ _ => rfl)).symm
  | m + 1 => by
      dsimp only [sumNat]
      rw [sumNat_swap f n m, ← sumNat_add]

private theorem sumNat_const (c : Nat) : ∀ n : Nat, sumNat (fun _ => c) n = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
      dsimp only [sumNat]
      rw [sumNat_const c n, Nat.succ_mul]

private theorem sumNat_split (f : Nat → Nat) (a : Nat) :
    ∀ b : Nat, sumNat f (a + b) = sumNat f a + sumNat (fun j => f (a + j)) b
  | 0 => rfl
  | b + 1 => by
      change sumNat f (a + b) + f (a + b) = sumNat f a + (sumNat (fun j => f (a + j)) b + f (a + b))
      rw [sumNat_split f a b, Nat.add_assoc]

private theorem sumNat_shift (f : Nat → Nat) :
    ∀ n : Nat, f 0 + sumNat (fun j => f (j + 1)) n = sumNat f (n + 1)
  | 0 => by dsimp only [sumNat]; omega
  | n + 1 => by
      dsimp only [sumNat]
      rw [← Nat.add_assoc, sumNat_shift f n]
      rfl

private theorem sumNat_rev (f : Nat → Nat) :
    ∀ n : Nat, sumNat (fun j => f (n - 1 - j)) n = sumNat f n
  | 0 => rfl
  | n + 1 => by
      dsimp only [sumNat]
      have hcongr : sumNat (fun j => f (n + 1 - 1 - j)) n =
          sumNat (fun j => f ((n - 1 - j) + 1)) n := by
        apply sumNat_congr
        intro j hj
        have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
        rw [this]
      have h0 : n + 1 - 1 - n = 0 := by omega
      rw [hcongr, h0, sumNat_rev (fun j => f (j + 1)) n, Nat.add_comm, sumNat_shift]
      rfl

private theorem polyPowCoeff_vanish (m : Nat) (hm : m ≥ 1) :
    ∀ (r k : Nat), k > r * (m - 1) → polyPowCoeff m r k = 0
  | 0, k, hk => by
      dsimp only [polyPowCoeff]
      have hne : k ≠ 0 := by omega
      simp [hne]
  | r + 1, k, hk => by
      dsimp only [polyPowCoeff]
      apply sumNat_zero
      intro j hj
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]
        apply polyPowCoeff_vanish m hm r (k - j)
        have hstep : (r + 1) * (m - 1) = r * (m - 1) + (m - 1) := Nat.succ_mul r (m - 1)
        omega
      · simp [hjk]

private theorem sumNat_extend_zero (f : Nat → Nat) (a b : Nat) (hab : a ≤ b)
    (hz : ∀ k, a ≤ k → f k = 0) : sumNat f b = sumNat f a := by
  have hb : b = a + (b - a) := by omega
  rw [hb, sumNat_split]
  have hzero : sumNat (fun j => f (a + j)) (b - a) = 0 :=
    sumNat_zero _ _ (fun j _ => hz (a + j) (by omega))
  rw [hzero, Nat.add_zero]

private theorem polyPowCoeff_sum (m : Nat) (hm : m ≥ 1) :
    ∀ r : Nat, sumNat (fun k => polyPowCoeff m r k) (r * (m - 1) + 1) = m ^ r
  | 0 => by simp [sumNat, polyPowCoeff]
  | r + 1 => by
      have hstep : (r + 1) * (m - 1) + 1 = r * (m - 1) + m := by
        rw [Nat.succ_mul]
        omega
      dsimp only [polyPowCoeff]
      rw [sumNat_swap]
      have hinner : ∀ j, j < m →
          sumNat (fun k => if j ≤ k then polyPowCoeff m r (k - j) else 0)
            ((r + 1) * (m - 1) + 1) = m ^ r := by
        intro j hj
        have hlen : (r + 1) * (m - 1) + 1 = j + ((r + 1) * (m - 1) + 1 - j) := by omega
        rw [hlen, sumNat_split]
        have hpre : sumNat (fun k => if j ≤ k then polyPowCoeff m r (k - j) else 0) j = 0 := by
          apply sumNat_zero
          intro k hk
          have hnot : ¬ j ≤ k := by omega
          simp [hnot]
        rw [hpre, Nat.zero_add]
        have hshift : sumNat (fun i => if j ≤ j + i then polyPowCoeff m r (j + i - j) else 0)
            ((r + 1) * (m - 1) + 1 - j) =
            sumNat (fun i => polyPowCoeff m r i) ((r + 1) * (m - 1) + 1 - j) := by
          apply sumNat_congr
          intro i _
          have hle : j ≤ j + i := by omega
          have hsub : j + i - j = i := by omega
          simp [hle, hsub]
        rw [hshift]
        have hge : r * (m - 1) + 1 ≤ (r + 1) * (m - 1) + 1 - j := by omega
        rw [sumNat_extend_zero _ (r * (m - 1) + 1) ((r + 1) * (m - 1) + 1 - j) hge
            (fun k hk => polyPowCoeff_vanish m hm r k (by omega))]
        exact polyPowCoeff_sum m hm r
      rw [sumNat_congr _ (fun _ => m ^ r) m hinner, sumNat_const, Nat.pow_succ, Nat.mul_comm]

private theorem polyPowCoeff_symm (m : Nat) (hm : m ≥ 1) :
    ∀ (r k : Nat), k ≤ r * (m - 1) →
      polyPowCoeff m r k = polyPowCoeff m r (r * (m - 1) - k)
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp [polyPowCoeff]
  | r + 1, k, hk => by
      have hstep : (r + 1) * (m - 1) = r * (m - 1) + (m - 1) := Nat.succ_mul r (m - 1)
      dsimp only [polyPowCoeff]
      rw [← sumNat_rev (fun j => if j ≤ (r + 1) * (m - 1) - k then
        polyPowCoeff m r ((r + 1) * (m - 1) - k - j) else 0) m]
      apply sumNat_congr
      intro j hj
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]
        by_cases hbd : k - j ≤ r * (m - 1)
        · have hle2 : m - 1 - j ≤ (r + 1) * (m - 1) - k := by omega
          simp only [hle2, ↓reduceIte]
          have hidx : (r + 1) * (m - 1) - k - (m - 1 - j) = r * (m - 1) - (k - j) := by omega
          rw [hidx]
          exact polyPowCoeff_symm m hm r (k - j) hbd
        · have hgt : k - j > r * (m - 1) := by omega
          rw [polyPowCoeff_vanish m hm r (k - j) hgt]
          have hnot : ¬ (m - 1 - j ≤ (r + 1) * (m - 1) - k) := by omega
          simp [hnot]
      · simp only [hjk, ↓reduceIte]
        have hle2 : m - 1 - j ≤ (r + 1) * (m - 1) - k := by omega
        simp only [hle2, ↓reduceIte]
        have hgt : (r + 1) * (m - 1) - k - (m - 1 - j) > r * (m - 1) := by omega
        exact (polyPowCoeff_vanish m hm r _ hgt).symm

/-! ### Part 3: Macaulay Socle Pairing Non-Degeneracy on `R_4` -/

private theorem comp3_invol (a : Fin 3) : comp3 (comp3 a) = a := by
  apply Fin.ext
  dsimp only [comp3]
  omega

private theorem compMono_invol (m : Mono4) : compMono (compMono m) = m := by
  rcases m with ⟨a, b, c, d⟩
  dsimp only [compMono]
  rw [comp3_invol, comp3_invol, comp3_invol, comp3_invol]

private theorem monoDeg_compMono (m : Mono4) : monoDeg (compMono m) = 8 - monoDeg m := by
  rcases m with ⟨a, b, c, d⟩
  dsimp only [monoDeg, compMono, comp3]
  omega

private theorem sumFin3_delta {K : Type} [CommRing K] (F : Fin 3 → K) (x₀ : Fin 3) :
    sumFin3 (fun x => if x = x₀ then F x else 0) = F x₀ := by
  rcases x₀ with ⟨n, hn⟩
  dsimp only [sumFin3]
  match n, hn with
  | 0, _ => simp [add_zero]
  | 1, _ => simp [zero_add, add_zero]
  | 2, _ => simp [zero_add]

private theorem sumFin3_congr {K : Type} [CommRing K] (f g : Fin 3 → K)
    (h : ∀ x : Fin 3, f x = g x) : sumFin3 f = sumFin3 g := by
  dsimp only [sumFin3]
  rw [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩]

private theorem part3_quartic :
    ∀ (K : Type) [CommRing K] (f : Mono4 → K),
      (∀ m : Mono4, monoDeg m ≠ 4 → f m = 0) →
      (∃ m₀ : Mono4, f m₀ ≠ 0) →
      ∃ g : Mono4 → K,
        (∀ m : Mono4, monoDeg m ≠ 4 → g m = 0) ∧
        soclePairing f g ≠ 0 := by
  intro K _ f hdeg ⟨m₀, hm₀⟩
  have hm₀_deg : monoDeg m₀ = 4 := by
    by_cases h4 : monoDeg m₀ = 4
    · exact h4
    · exact absurd (hdeg m₀ h4) hm₀
  refine ⟨fun m => if m = compMono m₀ then 1 else 0, ?_, ?_⟩
  · intro m hm
    by_cases heq : m = compMono m₀
    · rw [heq, monoDeg_compMono, hm₀_deg] at hm
      exact absurd rfl hm
    · simp [heq]
  · have hpair : soclePairing f (fun m => if m = compMono m₀ then 1 else 0) = f m₀ := by
      rcases m₀ with ⟨a₀, b₀, c₀, d₀⟩
      dsimp only [soclePairing]
      have hinner : ∀ a b c d : Fin 3,
          f (a, b, c, d) * (if compMono (a, b, c, d) = compMono (a₀, b₀, c₀, d₀) then (1 : K) else 0) =
            if a = a₀ then (if b = b₀ then (if c = c₀ then (if d = d₀ then f (a, b, c, d) else 0) else 0) else 0) else 0 := by
        intro a b c d
        have hiff : compMono (a, b, c, d) = compMono (a₀, b₀, c₀, d₀) ↔
            (a = a₀ ∧ b = b₀ ∧ c = c₀ ∧ d = d₀) := by
          constructor
          · intro h
            have h' := congrArg compMono h
            rw [compMono_invol, compMono_invol] at h'
            injection h' with ha hbcd
            injection hbcd with hb hcd
            injection hcd with hc hd
            exact ⟨ha, hb, hc, hd⟩
          · rintro ⟨rfl, rfl, rfl, rfl⟩
            rfl
        by_cases ha : a = a₀
        · by_cases hb : b = b₀
          · by_cases hc : c = c₀
            · by_cases hd : d = d₀
              · simp [ha, hb, hc, hd, mul_one]
              · have hne : compMono (a, b, c, d) ≠ compMono (a₀, b₀, c₀, d₀) :=
                  fun h => hd (hiff.1 h).2.2.2
                rw [if_neg hne, mul_zero]
                simp [ha, hb, hc, hd]
            · have hne : compMono (a, b, c, d) ≠ compMono (a₀, b₀, c₀, d₀) :=
                fun h => hc (hiff.1 h).2.2.1
              rw [if_neg hne, mul_zero]
              simp [ha, hb, hc]
          · have hne : compMono (a, b, c, d) ≠ compMono (a₀, b₀, c₀, d₀) :=
              fun h => hb (hiff.1 h).2.1
            rw [if_neg hne, mul_zero]
            simp [ha, hb]
        · have hne : compMono (a, b, c, d) ≠ compMono (a₀, b₀, c₀, d₀) :=
            fun h => ha (hiff.1 h).1
          rw [if_neg hne, mul_zero]
          simp [ha]
      have h1 : sumFin3 (fun a => sumFin3 fun b => sumFin3 fun c => sumFin3 fun d =>
            f (a, b, c, d) * (if compMono (a, b, c, d) = compMono (a₀, b₀, c₀, d₀) then 1 else 0)) =
          sumFin3 (fun a => if a = a₀ then
            sumFin3 (fun b => if b = b₀ then
              sumFin3 (fun c => if c = c₀ then
                sumFin3 (fun d => if d = d₀ then f (a, b, c, d) else 0)
              else 0)
            else 0)
          else 0) := by
        apply sumFin3_congr; intro a
        by_cases ha : a = a₀
        · simp only [ha, ↓reduceIte]
          apply sumFin3_congr; intro b
          by_cases hb : b = b₀
          · simp only [hb, ↓reduceIte]
            apply sumFin3_congr; intro c
            by_cases hc : c = c₀
            · simp only [hc, ↓reduceIte]
              apply sumFin3_congr; intro d
              rw [hinner a₀ b₀ c₀ d]
              simp
            · simp only [hc, ↓reduceIte]
              have hz : ∀ d : Fin 3, f (a₀, b₀, c, d) *
                  (if compMono (a₀, b₀, c, d) = compMono (a₀, b₀, c₀, d₀) then (1 : K) else 0) = 0 := by
                intro d; rw [hinner a₀ b₀ c d]; simp [hc]
              dsimp only [sumFin3]
              rw [hz, hz, hz, add_zero, add_zero]
          · simp only [hb, ↓reduceIte]
            have hz : ∀ c d : Fin 3, f (a₀, b, c, d) *
                (if compMono (a₀, b, c, d) = compMono (a₀, b₀, c₀, d₀) then (1 : K) else 0) = 0 := by
              intro c d; rw [hinner a₀ b c d]; simp [hb]
            dsimp only [sumFin3]
            simp only [hz, add_zero]
        · simp only [ha, ↓reduceIte]
          have hz : ∀ b c d : Fin 3, f (a, b, c, d) *
              (if compMono (a, b, c, d) = compMono (a₀, b₀, c₀, d₀) then (1 : K) else 0) = 0 := by
            intro b c d; rw [hinner a b c d]; simp [ha]
          dsimp only [sumFin3]
          simp only [hz, add_zero]
      rw [h1, sumFin3_delta, sumFin3_delta, sumFin3_delta, sumFin3_delta]
    rw [hpair]
    exact hm₀

end OMA.S_mo_343730

theorem OMA.solution : type_of% @OMA.S_mo_343730.main := by
  refine ⟨⟨?_, OMA.S_mo_343730.part1_cubic_lines⟩, ?_, ?_, ?_⟩
  · intro d hd
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [OMA.S_mo_343730.lineLatticePair]; omega
    · dsimp only [OMA.S_mo_343730.lineLatticePair]; omega
    · dsimp only [OMA.S_mo_343730.lineLatticePair]; omega
    · dsimp only [OMA.S_mo_343730.lineLatticePair]
      have h1 : d * (1 * 1) + (1 * 0 + 0 * 1) + (2 - d) * (0 * 0) = d := by omega
      have h2 : d * (0 * 0) + (0 * 1 + 1 * 0) + (2 - d) * (1 * 1) = 2 - d := by omega
      have h3 : d * (1 * 0) + (1 * 1 + 0 * 0) + (2 - d) * (0 * 1) = 1 := by omega
      rw [h1, h2, h3]
      exact OMA.S_mo_343730.gram_det_int d
    · dsimp only [OMA.S_mo_343730.lineLatticePair]; omega
    · dsimp only [OMA.S_mo_343730.lineLatticePair]
      exact OMA.S_mo_343730.prim_sq_int d
    · intro a b h0
      exact OMA.S_mo_343730.line_lattice_nondeg d a b hd h0
  · refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
            ⟨by decide, by decide, by decide⟩, ?_⟩
    intro d hd
    have hm : d - 1 ≥ 1 := by omega
    have hdm : d - 1 - 1 = d - 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      exact OMA.S_mo_343730.polyPowCoeff_vanish (d - 1) hm 4 k (by omega)
    · have hs := OMA.S_mo_343730.polyPowCoeff_sum (d - 1) hm 4
      rw [hdm] at hs
      exact hs
    · intro k hk
      have hs := OMA.S_mo_343730.polyPowCoeff_symm (d - 1) hm 4 k (by omega)
      rw [hdm] at hs
      exact hs
  · refine ⟨fun _ _ _ ivhs z02 hsub v γ => hsub (ivhs v γ), OMA.S_mo_343730.part3_quartic⟩
  · intro K _ f₂ g₂ F₃
    refine ⟨?_, ?_⟩
    · intro z w; simp only [zero_mul, zero_add]
    · intro t z w; simp only [zero_mul, zero_add]
