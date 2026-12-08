import OMAReductions.R_oeis_a076361_R1

/-! Disjoint integer intervals encode all multiples of all large squares.
The interval for d lies between X/d (excluded) and X/(d-1) (included). -/

private theorem square_slot {X d : ℕ} (hd : 2 ≤ d) :
    X/d + X/(d*d) ≤ X/(d-1) := by
  have h : X/(d*d)*d ≤ X/d := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d-1)).mpr
  calc
    _ = X/d*(d-1) + X/(d*d)*(d-1) := Nat.add_mul .. 
    _ ≤ X/d*(d-1) + X/d := Nat.add_le_add_left
      ((Nat.mul_le_mul_left _ (Nat.sub_le d 1)).trans h) _
    _ = X/d*d := by rw [←Nat.mul_succ]; congr 1; omega
    _ ≤ X := Nat.div_mul_le_self _ _

private theorem div_antitone {X a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    X/b ≤ X/a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  exact (Nat.mul_le_mul_left _ hab).trans (Nat.div_mul_le_self _ _)

theorem OMA.solution : OMA.R_oeis_a076361_R1.H2 := by
  intro t ht
  classical
  let X := t^9
  let bad := ((Finset.Ioc t X).filter (fun m => t^2 ≤ m.minFac)).filter
    (fun m => ¬ Squarefree m)
  have witness (m : ℕ) (hm : m ∈ bad) :
      ∃ d : ℕ, t^2 ≤ d ∧ d*d ∣ m ∧ 0 < m ∧ m ≤ X := by
    obtain ⟨hr,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi,hrough⟩ := Finset.mem_filter.mp hr
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨d,hd,hdiv⟩ := hn
    exact ⟨d, hrough.trans (Nat.minFac_le_of_dvd hd.two_le
      ((dvd_mul_right d d).trans hdiv)), hdiv, by omega, hu⟩
  let factor (m : ℕ) := if h : m ∈ bad then (witness m h).choose else 1
  have spec (m : ℕ) (hm : m ∈ bad) :
      t^2 ≤ factor m ∧ factor m * factor m ∣ m ∧ 0 < m ∧ m ≤ X := by
    simpa [factor, hm] using (witness m hm).choose_spec
  let encode (m : ℕ) := X/factor m + m/(factor m * factor m)
  have bounds (m : ℕ) (hm : m ∈ bad) :
      X/factor m < encode m ∧ encode m ≤ X/(factor m - 1) := by
    obtain ⟨hd,hdiv,hmpos,hmX⟩ := spec m hm
    have hd' : 2 ≤ factor m := by nlinarith
    have pos := Nat.div_pos (Nat.le_of_dvd hmpos hdiv)
      (Nat.mul_pos (by omega : 0 < factor m) (by omega))
    refine ⟨by dsimp [encode]; omega, ?_⟩
    exact (Nat.add_le_add_left (Nat.div_le_div_right hmX) _).trans (square_slot hd')
  have separated (m n : ℕ) (hm : m∈bad) (hn : n∈bad) (hlt : factor m < factor n) :
      encode n < encode m := by
    have hmpos := (spec m hm).1
    have hpos : 0 < factor m := by nlinarith
    exact lt_of_le_of_lt ((bounds n hn).2.trans (div_antitone hpos (by omega))) (bounds m hm).1
  calc
    bad.card ≤ (Finset.Icc 1 (t^8)).card := by
      apply Finset.card_le_card_of_injOn encode
      · intro m hm
        have h := bounds m hm
        have hd := (spec m hm).1
        have ht' : t ≤ factor m-1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ factor m by nlinarith)]
        have hub := (h.2.trans (div_antitone (by omega : 0<t) ht'))
        have hdiv : X/t = t^8 := by
          dsimp [X]; rw [show t^9=t^8*t by ring, Nat.mul_div_cancel _ (by omega)]
        exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h.1, hdiv ▸ hub⟩
      · intro m hm n hn he
        have he' : encode m = encode n := he
        have same : factor m = factor n := by
          rcases lt_trichotomy (factor m) (factor n) with h|h|h
          · have := separated m n hm hn h; omega
          · exact h
          · have := separated n m hn hm h; omega
        dsimp [encode] at he'
        rw [same] at he'
        have quot := Nat.add_left_cancel he'
        have dm := (spec m hm).2.1
        rw [same] at dm
        simpa [Nat.div_mul_cancel dm, Nat.div_mul_cancel (spec n hn).2.1] using
          congrArg (fun u => u*(factor n*factor n)) quot
    _ = t^8 := by simp

