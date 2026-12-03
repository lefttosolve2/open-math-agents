import OMAReductions.R_oeis_a235613_R1

-- Step oeis-a235613.R1.H1: hypothesis H1 of reduction oeis-a235613.R1
-- Credit: @walterreade

namespace A235613H1

private def oddPrimes167 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

private lemma oddPrimes167_sorted : oddPrimes167.Pairwise (· ≤ ·) := by decide

private lemma oddPrimes167_ge2 : ∀ d ∈ oddPrimes167, 2 ≤ d := by decide

set_option maxRecDepth 2000 in
private lemma oddPrimes167_complete :
    ∀ p : Fin 167, p.val.Prime → p.val ≠ 2 → p.val ∈ oddPrimes167 := by decide

private def noDivList (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    match Nat.ble (Nat.add n 1) (Nat.mul d d) with
    | true => true
    | false =>
      match Nat.beq (Nat.mod n d) 0 with
      | true => false
      | false => noDivList n ds

private lemma noDivList_sound :
    ∀ (L : List ℕ) (n : ℕ), L.Pairwise (· ≤ ·) → noDivList n L = true →
      ∀ d ∈ L, d * d ≤ n → ¬ (d ∣ n)
  | [], _, _, _, _, hd, _ => nomatch hd
  | a :: ds, n, hpw, h, d, hd, hsq => by
    dsimp only [noDivList] at h
    cases hle : Nat.ble (Nat.add n 1) (Nat.mul a a) <;> rw [hle] at h
    · dsimp only at h
      cases hmod : Nat.beq (Nat.mod n a) 0 <;> rw [hmod] at h
      · dsimp only at h
        rcases List.mem_cons.mp hd with rfl | hmem
        · intro hdvd
          have hm0 : Nat.mod n d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [hm0] at hmod; exact Bool.noConfusion hmod
        · exact noDivList_sound ds n (List.pairwise_cons.mp hpw).2 h d hmem hsq
      · dsimp only at h; exact Bool.noConfusion h
    · have hgt : n + 1 ≤ a * a := by
        have := Nat.le_of_ble_eq_true hle; simpa only [Nat.add_eq, Nat.mul_eq] using this
      have hae : a ≤ d := by
        rcases List.mem_cons.mp hd with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw).1 d hmem
      have : a * a ≤ d * d := Nat.mul_le_mul hae hae
      omega

private def isPrimeOdd (n : ℕ) : Bool :=
  match Nat.ble 3 n with
  | false => false
  | true =>
    match Nat.ble (Nat.add n 1) 27889 with
    | false => false
    | true =>
      match Nat.beq (Nat.mod n 2) 1 with
      | false => false
      | true => noDivList n oddPrimes167

private lemma isPrimeOdd_sound {n : ℕ} (h : isPrimeOdd n = true) : n.Prime := by
  dsimp only [isPrimeOdd] at h
  cases h1 : Nat.ble 3 n <;> rw [h1] at h
  · dsimp only at h; exact Bool.noConfusion h
  · dsimp only at h
    cases h2 : Nat.ble (Nat.add n 1) 27889 <;> rw [h2] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases h3 : Nat.beq (Nat.mod n 2) 1 <;> rw [h3] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        have hn3 : 3 ≤ n := Nat.le_of_ble_eq_true h1
        have hnlt : n < 167 * 167 := by
          have := Nat.le_of_ble_eq_true h2; simp only [Nat.add_eq] at this; omega
        have hodd : n % 2 = 1 := Nat.eq_of_beq_eq_true h3
        by_contra hnp
        have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hsq : n.minFac * n.minFac ≤ n := by
          have := Nat.minFac_sq_le_self (by omega) hnp; simpa [sq] using this
        have hplt : n.minFac < 167 := by nlinarith
        have hne2 : n.minFac ≠ 2 := by intro h2eq; rw [h2eq] at hdvd; omega
        have hmem : n.minFac ∈ oddPrimes167 := oddPrimes167_complete ⟨n.minFac, hplt⟩ hp hne2
        exact noDivList_sound oddPrimes167 n oddPrimes167_sorted h n.minFac hmem hsq hdvd

private def hasDivList (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds =>
    match Nat.ble (Nat.add d 1) n with
    | false => false
    | true =>
      match Nat.beq (Nat.mod n d) 0 with
      | true => true
      | false => hasDivList n ds

private lemma hasDivList_sound :
    ∀ (L : List ℕ) (n : ℕ), (∀ d ∈ L, 2 ≤ d) → hasDivList n L = true → ¬ n.Prime
  | [], _, _, h => Bool.noConfusion h
  | d :: ds, n, hge, h => by
    dsimp only [hasDivList] at h
    cases hlt : Nat.ble (Nat.add d 1) n <;> rw [hlt] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hmod : Nat.beq (Nat.mod n d) 0 <;> rw [hmod] at h
      · dsimp only at h; exact hasDivList_sound ds n (fun x hx => hge x (List.mem_cons_of_mem d hx)) h
      · have hdlt : d < n := by
          have := Nat.le_of_ble_eq_true hlt; simp only [Nat.add_eq] at this; omega
        have hd2 : 2 ≤ d := hge d List.mem_cons_self
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
        exact Nat.not_prime_of_dvd_of_lt hdvd (by omega) hdlt

private def allCompOdd (m : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
    match hasDivList m oddPrimes167 with
    | true => allCompOdd (Nat.add m 2) t
    | false => false

private lemma allCompOdd_sound :
    ∀ (t m : ℕ), 3 ≤ m → m % 2 = 1 → allCompOdd m t = true →
      ∀ x, m ≤ x → x < m + 2 * t → ¬ x.Prime
  | 0, _, _, _, _, _, h1, h2 => by omega
  | t + 1, m, hm3, hmodd, h, x, h1, h2 => by
    dsimp only [allCompOdd] at h
    cases hd : hasDivList m oddPrimes167 <;> rw [hd] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      by_cases hxm : x = m
      · rw [hxm]; exact hasDivList_sound oddPrimes167 m oddPrimes167_ge2 hd
      · by_cases hxm1 : x = m + 1
        · rw [hxm1]
          have h2d : 2 ∣ m + 1 := by omega
          exact Nat.not_prime_of_dvd_of_lt h2d (by omega) (by omega)
        · exact allCompOdd_sound t (m + 2) (by omega) (by omega) h x (by omega) (by omega)

private lemma count_step {p q idx : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1)
    (hcnt : Nat.count Nat.Prime p = idx) (hlt : p < q)
    (hno : ∀ x, p + 2 ≤ x → x < q → ¬ x.Prime) :
    Nat.count Nat.Prime q = idx + 1 := by
  rw [Nat.count_eq_card_filter_range] at hcnt ⊢
  have hset : (Finset.range q).filter Nat.Prime = insert p ((Finset.range p).filter Nat.Prime) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hxq, hxp⟩
      rcases lt_trichotomy x p with hxlt | rfl | hxgt
      · exact Or.inr ⟨hxlt, hxp⟩
      · exact Or.inl rfl
      · exfalso
        by_cases hx1 : x = p + 1
        · subst hx1
          have h2 : 2 ∣ p + 1 := by omega
          exact Nat.not_prime_of_dvd_of_lt h2 (by omega) (by omega) hxp
        · exact hno x (by omega) hxq hxp
    · rintro (rfl | ⟨hxlt, hxp⟩)
      · exact ⟨hlt, hp⟩
      · exact ⟨hxlt.trans hlt, hxp⟩
  rw [hset, Finset.card_insert_of_notMem]
  · change ((Finset.range p).filter Nat.Prime).card = idx at hcnt
    omega
  · simp [Finset.mem_filter, Finset.mem_range]

-- Reusable Lucas primality certificate verifier
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc => match Nat.beq e 0 with | true => some acc | false => none
  | fuel + 1, b, e, m, acc =>
    match Nat.beq e 0 with
    | true => some acc
    | false =>
      let acc' := match Nat.beq (Nat.mod e 2) 1 with
        | true => Nat.mod (Nat.mul acc b) m
        | false => acc
      powModAux fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m acc'

private lemma powModAux_sound :
    ∀ (fuel b e m acc r : ℕ), powModAux fuel b e m acc = some r →
      (r : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e
  | 0, b, e, m, acc, r, h => by
    dsimp only [powModAux] at h
    cases he : Nat.beq e 0 <;> rw [he] at h
    · dsimp only at h; cases h
    · dsimp only at h; injection h with hr; subst hr
      have he0 : e = 0 := Nat.eq_of_beq_eq_true he; subst he0; simp
  | fuel + 1, b, e, m, acc, r, h => by
    dsimp only [powModAux] at h
    cases he : Nat.beq e 0 <;> rw [he] at h
    · dsimp only at h
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      cases hbit : Nat.beq (Nat.mod e 2) 1 <;> rw [hbit] at h
      · dsimp only at h
        have hm0 : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h1 => by have : Nat.mod e 2 = 1 := h1; rw [this] at hbit; exact Bool.noConfusion hbit
          omega
        have ih := powModAux_sound fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m acc r h
        rw [ih]
        have hcast : ((Nat.mod (Nat.mul b b) m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
          change (((b * b) % m : ℕ) : ZMod m) = _; rw [ZMod.natCast_mod, Nat.cast_mul]
        rw [hcast]
        have hexp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hexp, pow_mul, sq]
        rfl
      · dsimp only at h
        have hm1 : e % 2 = 1 := Nat.eq_of_beq_eq_true hbit
        have ih := powModAux_sound fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m
          (Nat.mod (Nat.mul acc b) m) r h
        rw [ih]
        have hcast1 : ((Nat.mod (Nat.mul b b) m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
          change (((b * b) % m : ℕ) : ZMod m) = _; rw [ZMod.natCast_mod, Nat.cast_mul]
        have hcast2 : ((Nat.mod (Nat.mul acc b) m : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) := by
          change (((acc * b) % m : ℕ) : ZMod m) = _; rw [ZMod.natCast_mod, Nat.cast_mul]
        rw [hcast1, hcast2]
        have hexp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hexp, pow_add, pow_mul, sq, pow_one]
        change (acc : ZMod m) * (b : ZMod m) * ((b : ZMod m) * (b : ZMod m)) ^ (e / 2) = _
        ring
    · dsimp only at h; injection h with hr; subst hr
      have he0 : e = 0 := Nat.eq_of_beq_eq_true he; subst he0; simp

private def powNat (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => Nat.mul b (powNat b e)

private lemma powNat_eq (b : ℕ) : ∀ e, powNat b e = b ^ e
  | 0 => rfl
  | e + 1 => by dsimp only [powNat]; rw [powNat_eq b e, pow_succ']; rfl

private inductive PrimCert where
  | two : PrimCert
  | small : PrimCert
  | lucas (a : ℕ) (factors : List (ℕ × ℕ × PrimCert)) : PrimCert

private def checkCert (p : ℕ) : PrimCert → Bool
  | .two => Nat.beq p 2
  | .small => isPrimeOdd p
  | .lucas a fs =>
    match Nat.ble 3 p with
    | false => false
    | true =>
      let pm1 := Nat.sub p 1
      let a' := Nat.mod a p
      match powModAux 24 a' pm1 p 1 with
      | some 1 => checkFactors p a' pm1 1 fs
      | _ => false
where
  checkFactors (p a' pm1 prod : ℕ) : List (ℕ × ℕ × PrimCert) → Bool
    | [] => Nat.beq prod pm1
    | (r, e, c) :: rest =>
      match Nat.ble 1 e with
      | false => false
      | true =>
        match checkCert r c with
        | false => false
        | true =>
          match powModAux 24 a' (Nat.div pm1 r) p 1 with
          | none => false
          | some v =>
            match Nat.ble (Nat.add v 1) p with
            | false => false
            | true =>
              match Nat.beq v 1 with
              | true => false
              | false => checkFactors p a' pm1 (Nat.mul prod (powNat r e)) rest

private lemma zmod_ne_one_of_lt {p v : ℕ} (hp : 1 < p) (hv : v < p) (hne : v ≠ 1) :
    (v : ZMod p) ≠ 1 := by
  intro h
  have : Fact (1 < p) := ⟨hp⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hv, ZMod.val_one] at hval
  exact hne hval

private lemma checkCert_sound : ∀ (c : PrimCert) (p : ℕ), checkCert p c = true → p.Prime
  | .two, p, h => by dsimp only [checkCert] at h; rw [Nat.eq_of_beq_eq_true h]; exact Nat.prime_two
  | .small, p, h => isPrimeOdd_sound h
  | .lucas a fs, p, h => by
    dsimp only [checkCert] at h
    cases hp3 : Nat.ble 3 p <;> rw [hp3] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      have hp1 : 1 < p := by have := Nat.le_of_ble_eq_true hp3; omega
      cases hpow : powModAux 24 (Nat.mod a p) (Nat.sub p 1) p 1 with
      | none => rw [hpow] at h; exact Bool.noConfusion h
      | some v =>
        rw [hpow] at h
        cases v with
        | zero => exact Bool.noConfusion h
        | succ v' =>
          cases v' with
          | succ _ => exact Bool.noConfusion h
          | zero =>
            have ha1 : ((a : ZMod p)) ^ (p - 1) = 1 := by
              have hps := powModAux_sound 24 (Nat.mod a p) (Nat.sub p 1) p 1 1 hpow
              have hcast : ((Nat.mod a p : ℕ) : ZMod p) = (a : ZMod p) := by
                change ((a % p : ℕ) : ZMod p) = _; exact ZMod.natCast_mod a p
              rw [hcast, Nat.cast_one, one_mul] at hps; exact hps.symm
            have hfac : ∀ (L : List (ℕ × ℕ × PrimCert)) (prod : ℕ),
                (∀ x ∈ L, ∀ r, checkCert r x.2.2 = true → r.Prime) →
                checkCert.checkFactors p (Nat.mod a p) (Nat.sub p 1) prod L = true →
                ∃ M : ℕ, prod * M = p - 1 ∧
                  ∀ q : ℕ, q.Prime → q ∣ M → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
              intro L
              induction L with
              | nil =>
                intro prod _ hf
                dsimp only [checkCert.checkFactors] at hf
                refine ⟨1, by rw [mul_one]; exact Nat.eq_of_beq_eq_true hf, ?_⟩
                intro q hqp hqd
                exact absurd (Nat.le_of_dvd (by omega) hqd) (by have := hqp.two_le; omega)
              | cons head rest ih =>
                rcases head with ⟨r, e, cr⟩
                intro prod hsz hf
                dsimp only [checkCert.checkFactors] at hf
                cases he : Nat.ble 1 e <;> rw [he] at hf
                · dsimp only at hf; exact Bool.noConfusion hf
                · dsimp only at hf
                  cases hcr : checkCert r cr <;> rw [hcr] at hf
                  · dsimp only at hf; exact Bool.noConfusion hf
                  · dsimp only at hf
                    cases hpv : powModAux 24 (Nat.mod a p) (Nat.div (Nat.sub p 1) r) p 1 with
                    | none => rw [hpv] at hf; exact Bool.noConfusion hf
                    | some w =>
                      rw [hpv] at hf; dsimp only at hf
                      cases hwlt : Nat.ble (Nat.add w 1) p <;> rw [hwlt] at hf
                      · dsimp only at hf; exact Bool.noConfusion hf
                      · dsimp only at hf
                        cases hw1 : Nat.beq w 1 <;> rw [hw1] at hf
                        · dsimp only at hf
                          have hrp : r.Prime := hsz (r, e, cr) List.mem_cons_self r hcr
                          have hrest := ih (Nat.mul prod (powNat r e))
                            (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) hf
                          rcases hrest with ⟨M', hprod', hdiv'⟩
                          refine ⟨r ^ e * M', ?_, ?_⟩
                          · rw [← mul_assoc, ← powNat_eq]; exact hprod'
                          · intro q hqp hqmul
                            rcases hqp.dvd_mul.mp hqmul with hqpow | hqM'
                            · have hqr : q ∣ r := hqp.dvd_of_dvd_pow hqpow
                              have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
                              subst hqeq
                              have hps := powModAux_sound 24 (Nat.mod a p) (Nat.div (Nat.sub p 1) q) p 1 w hpv
                              have hcast : ((Nat.mod a p : ℕ) : ZMod p) = (a : ZMod p) := by
                                change ((a % p : ℕ) : ZMod p) = _; exact ZMod.natCast_mod a p
                              rw [hcast, Nat.cast_one, one_mul] at hps
                              change (w : ZMod p) = (a : ZMod p) ^ ((p - 1) / q) at hps
                              rw [← hps]
                              have hlt : w < p := by
                                have := Nat.le_of_ble_eq_true hwlt; simp only [Nat.add_eq] at this; omega
                              have hne : w ≠ 1 := by intro heq; subst heq; exact Bool.noConfusion hw1
                              exact zmod_ne_one_of_lt hp1 hlt hne
                            · exact hdiv' q hqp hqM'
                        · dsimp only at hf; exact Bool.noConfusion hf
            have ⟨M, hM, hdiv⟩ := hfac fs 1 (fun x hx r hr => checkCert_sound x.2.2 r hr) h
            rw [one_mul] at hM
            apply lucas_primality p (a : ZMod p) ha1
            intro q hqp hqd
            rw [← hM] at hqd
            exact hdiv q hqp hqd
termination_by c => sizeOf c
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem hx
  rcases x with ⟨r', e', cr'⟩
  simp only [Prod.mk.sizeOf_spec] at hmem ⊢
  omega

private def checkPSteps (j p endP : ℕ) : List (ℕ × Option PrimCert) → List ℕ → Option (List ℕ)
  | [], ts => match Nat.beq p endP with | true => some ts | false => none
  | (h, oc) :: rest, ts =>
    match Nat.ble 1 h with
    | false => none
    | true =>
      let q := Nat.add p (Nat.mul 2 h)
      match isPrimeOdd q with
      | false => none
      | true =>
        match allCompOdd (Nat.add p 2) (Nat.sub h 1) with
        | false => none
        | true =>
          match oc with
          | none => checkPSteps (Nat.add j 1) q endP rest ts
          | some cert =>
            match ts with
            | [] => none
            | t :: ts' =>
              match Nat.beq j t with
              | false => none
              | true =>
                match checkCert (Nat.sub (Nat.mul j (Nat.add j 1)) p) cert with
                | false => none
                | true => checkPSteps (Nat.add j 1) q endP rest ts'

private lemma checkPSteps_sound :
    ∀ (L : List (ℕ × Option PrimCert)) (j p endP : ℕ) (ts tsOut : List ℕ),
      2 ≤ j → 3 ≤ p → p % 2 = 1 → p.Prime → Nat.count Nat.Prime p = j - 1 →
      checkPSteps j p endP L ts = some tsOut →
      endP.Prime ∧ 3 ≤ endP ∧ endP % 2 = 1 ∧ Nat.count Nat.Prime endP = j + L.length - 1 ∧
      ∀ t ∈ ts, t ∉ tsOut → OMA.S_oeis_a235613.T t
  | [], j, p, endP, ts, tsOut, _, hp3, hpodd, hpp, hcnt, h => by
    dsimp only [checkPSteps] at h
    cases heq : Nat.beq p endP <;> rw [heq] at h
    · dsimp only at h; cases h
    · dsimp only at h; injection h with hts; subst hts
      have hpeq : p = endP := Nat.eq_of_beq_eq_true heq; subst hpeq
      exact ⟨hpp, hp3, hpodd, by simpa using hcnt, fun _ ht hnot => (hnot ht).elim⟩
  | (hg, oc) :: rest, j, p, endP, ts, tsOut, hj, hp3, hpodd, hpp, hcnt, h => by
    dsimp only [checkPSteps] at h
    cases hhg : Nat.ble 1 hg <;> rw [hhg] at h
    · dsimp only at h; cases h
    · dsimp only at h
      set q := Nat.add p (Nat.mul 2 hg)
      cases hq : isPrimeOdd q <;> rw [hq] at h
      · dsimp only at h; cases h
      · dsimp only at h
        cases hcomp : allCompOdd (Nat.add p 2) (Nat.sub hg 1) <;> rw [hcomp] at h
        · dsimp only at h; cases h
        · dsimp only at h
          have hhg1 : 1 ≤ hg := Nat.le_of_ble_eq_true hhg
          have hqeq : q = p + 2 * hg := by simp only [q, Nat.add_eq, Nat.mul_eq]
          have hqp : q.Prime := isPrimeOdd_sound hq
          have hno : ∀ x, p + 2 ≤ x → x < q → ¬ x.Prime := by
            intro x hx1 hx2
            exact allCompOdd_sound (hg - 1) (p + 2) (by omega) (by omega)
              (by simpa only [Nat.add_eq, Nat.sub_eq] using hcomp) x hx1 (by omega)
          have hcntq : Nat.count Nat.Prime q = j := by
            have := count_step hpp hp3 hpodd hcnt (by omega : p < q) hno; omega
          cases oc with
          | none =>
            dsimp only at h
            have htail := checkPSteps_sound rest (j + 1) q endP ts tsOut
              (by omega) (by omega) (by omega) hqp (by omega) (by simpa only [Nat.add_eq] using h)
            exact ⟨htail.1, htail.2.1, htail.2.2.1, by simp only [List.length_cons]; omega, htail.2.2.2.2⟩
          | some cert =>
            dsimp only at h
            cases ts with
            | nil => cases h
            | cons t0 ts' =>
              dsimp only at h
              cases hjt : Nat.beq j t0 <;> rw [hjt] at h
              · dsimp only at h; cases h
              · dsimp only at h
                cases hcert : checkCert (Nat.sub (Nat.mul j (Nat.add j 1)) p) cert <;> rw [hcert] at h
                · dsimp only at h; cases h
                · dsimp only at h
                  have hjteq : j = t0 := Nat.eq_of_beq_eq_true hjt
                  subst hjteq
                  have htail := checkPSteps_sound rest (j + 1) q endP ts' tsOut
                    (by omega) (by omega) (by omega) hqp (by omega) (by simpa only [Nat.add_eq] using h)
                  refine ⟨htail.1, htail.2.1, htail.2.2.1, by simp only [List.length_cons]; omega, ?_⟩
                  intro t ht hnot
                  rcases List.mem_cons.mp ht with rfl | hmem
                  · have hpj : OMA.S_oeis_a235613.pr t = p := by
                      change Nat.nth Nat.Prime (t - 1) = p
                      have := Nat.nth_count hpp; rwa [hcnt] at this
                    refine ⟨by omega, ?_⟩
                    rw [hpj]
                    simpa only [Nat.sub_eq, Nat.mul_eq, Nat.add_eq] using checkCert_sound cert _ hcert
                  · exact htail.2.2.2.2 t hmem hnot

private def checkPBlocks (j p endP : ℕ) : List (ℕ × ℕ × List (ℕ × Option PrimCert)) → List ℕ → Bool
  | [], [] => Nat.beq p endP
  | [], _ :: _ => false
  | (cnt, midP, L) :: rest, ts =>
    match Nat.beq L.length cnt with
    | false => false
    | true =>
      match checkPSteps j p midP L ts with
      | none => false
      | some ts' => checkPBlocks (Nat.add j cnt) midP endP rest ts'

private lemma checkPBlocks_sound :
    ∀ (B : List (ℕ × ℕ × List (ℕ × Option PrimCert))) (j p endP : ℕ) (ts : List ℕ),
      2 ≤ j → 3 ≤ p → p % 2 = 1 → p.Prime → Nat.count Nat.Prime p = j - 1 →
      checkPBlocks j p endP B ts = true →
      ∀ t ∈ ts, OMA.S_oeis_a235613.T t
  | [], _, _, _, [], _, _, _, _, _, _, _, ht => nomatch ht
  | [], _, _, _, _ :: _, _, _, _, _, _, h, _, _ => Bool.noConfusion h
  | (cnt, midP, L) :: rest, j, p, endP, ts, hj, hp3, hpodd, hpp, hcnt, h, t, ht => by
    dsimp only [checkPBlocks] at h
    cases hlen : Nat.beq L.length cnt <;> rw [hlen] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hst : checkPSteps j p midP L ts with
      | none => rw [hst] at h; exact Bool.noConfusion h
      | some ts' =>
        rw [hst] at h; dsimp only at h
        have hL : L.length = cnt := Nat.eq_of_beq_eq_true hlen
        have hstep := checkPSteps_sound L j p midP ts ts' hj hp3 hpodd hpp hcnt hst
        by_cases hmem : t ∈ ts'
        · exact checkPBlocks_sound rest (j + cnt) midP endP ts' (by omega)
            hstep.2.1 hstep.2.2.1 hstep.1 (by omega) (by simpa only [Nat.add_eq] using h) t hmem
        · exact hstep.2.2.2.2 t ht hmem

private def tTable : List ℕ :=
  [2, 3, 4, 5, 6, 8, 9, 11, 14, 15, 18, 19, 20, 21, 26, 27, 29, 34, 36, 37, 38, 41, 44, 45, 48, 53, 54, 57, 61, 62, 69, 70, 71, 85, 86, 87, 89, 90, 98, 99, 102, 105, 112, 114, 117, 119, 131, 134, 135, 136, 137, 141, 145, 147, 149, 150, 153, 156, 157, 162, 170, 171, 175, 176, 180, 183, 187, 189, 198, 200, 201, 207, 210, 213, 215, 217, 218, 221, 228, 230, 233, 237, 244, 255, 263, 267, 270, 271, 278, 281, 287, 289, 291, 293, 299, 314, 315, 320, 322, 329, 331, 337, 339, 341, 345, 351, 356, 357, 359, 366, 374, 386, 389, 390, 391, 405, 406, 407, 408, 415, 417, 420, 429, 431, 433, 434, 439, 456, 457, 465, 466, 471, 476, 477, 480, 481, 487, 489, 494, 495, 496, 499, 500, 505, 508, 510, 513, 515, 520, 524, 525, 534, 535, 546, 551, 555, 558, 559, 565, 570, 571, 572, 573, 575, 580, 588, 594, 597, 604, 608, 609, 614, 615, 617, 618, 624, 629, 631, 632, 651, 654, 655, 659, 667, 669, 681, 687, 692, 696, 698, 699, 701, 702, 710, 711, 714, 716, 725, 729, 734, 735, 739, 748, 751, 755, 756, 761, 765, 766, 767, 770, 775, 786, 792, 793, 809, 817, 825, 831, 833, 837, 840, 848, 854, 858, 859, 864, 866, 867, 877, 895, 902, 906, 907, 908, 911, 915, 917, 922, 926, 935, 936, 939, 945, 954, 958, 962, 975, 978, 987, 992, 1006, 1009, 1011, 1019, 1020, 1031, 1033, 1035, 1041, 1046, 1052, 1053, 1055, 1065, 1076, 1083, 1085, 1087, 1089, 1093, 1094, 1100, 1103, 1104, 1107, 1108, 1110, 1130, 1132, 1136, 1139, 1143, 1160, 1161, 1164, 1170, 1184, 1185, 1200, 1202, 1203, 1205, 1210, 1214, 1215, 1217, 1220, 1232, 1235, 1236, 1239, 1259, 1274, 1275, 1287, 1298, 1300, 1301, 1305, 1306, 1307, 1317, 1326, 1337, 1370, 1380, 1385, 1386, 1395, 1397, 1398, 1404, 1416, 1419, 1421, 1424, 1425, 1431, 1433, 1440, 1443, 1445, 1446, 1460, 1487, 1491, 1494, 1497, 1500, 1502, 1503, 1504, 1506, 1509, 1514, 1521, 1531, 1547, 1550, 1575, 1593, 1623, 1624, 1628, 1648, 1664, 1694, 1699]

set_option maxRecDepth 16000 in
private def pBlocks : List (ℕ × ℕ × List (ℕ × Option PrimCert)) := [
  (30, 131, [(1, some .small), (1, some .small), (2, some .small), (1, some .small), (2, some .small), (1, none), (2, some .small), (3, some .small), (1, none), (3, some .small), (2, none), (1, none), (2, some .small), (3, some .small), (3, none), (1, none), (3, some .small), (2, some .small), (1, some .small), (3, some .small), (2, none), (3, none), (4, none), (2, none), (1, some .small), (2, some .small), (1, none), (2, some .small), (7, none), (2, none)]),
  (30, 293, [(3, none), (1, none), (5, some .small), (1, none), (3, some .small), (3, some .small), (2, some .small), (3, none), (3, none), (1, some .small), (5, none), (1, none), (2, some .small), (1, some .small), (6, none), (6, none), (2, some .small), (1, none), (2, none), (3, none), (1, none), (5, some .small), (3, some .small), (3, none), (3, none), (1, some .small), (3, none), (2, none), (1, none), (5, some .small)]),
  (30, 479, [(7, some .small), (2, none), (1, none), (2, none), (7, none), (3, none), (5, none), (1, some .small), (2, some .small), (3, some .small), (4, none), (3, none), (3, none), (2, none), (3, none), (4, none), (2, none), (4, none), (5, none), (1, none), (5, none), (1, none), (3, none), (2, some .small), (3, some .small), (4, some .small), (2, none), (1, some .small), (2, some .small), (6, none)]),
  (30, 673, [(4, none), (2, none), (4, none), (2, none), (3, none), (6, none), (1, some .small), (9, some .small), (3, none), (5, none), (3, some .small), (3, none), (1, none), (3, some .small), (5, none), (3, none), (3, none), (1, none), (3, none), (3, none), (2, some .small), (1, none), (6, some .small), (5, none), (1, none), (2, some .small), (3, none), (3, some .small), (1, none), (6, none)]),
  (30, 881, [(2, none), (3, none), (4, none), (5, none), (4, none), (5, none), (4, none), (3, none), (3, none), (2, some .small), (4, none), (3, none), (2, some .small), (4, some .small), (2, some .small), (7, some .small), (5, none), (6, none), (1, none), (5, some .small), (1, none), (2, none), (1, none), (5, some .small), (7, none), (2, some .small), (1, none), (2, some .small), (7, some .small), (2, none)]),
  (30, 1091, [(1, none), (2, some .small), (10, none), (2, none), (4, some .small), (5, some .small), (4, none), (2, none), (3, none), (3, none), (7, some .small), (2, none), (3, none), (3, none), (4, none), (3, none), (6, none), (2, none), (3, some (.lucas 5 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (167, 1, .small)])), (1, some (.lucas 15 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (13, 2, .small)])), (5, none), (1, none), (3, none), (5, some (.lucas 17 [(2, 6, .two), (3, 1, .small), (5, 1, .small), (31, 1, .small)])), (1, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (29, 1, .small), (173, 1, .small)])), (5, none), (1, none), (3, none), (9, some (.lucas 7 [(2, 1, .two), (5, 1, .small), (23, 1, .small), (137, 1, .small)])), (2, none)]),
  (30, 1301, [(1, none), (2, some (.lucas 6 [(2, 1, .two), (7, 1, .small), (13, 1, .small), (179, 1, .small)])), (3, none), (3, none), (4, none), (3, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (31, 1, .small), (61, 1, .small)])), (3, none), (11, some (.lucas 2 [(2, 2, .two), (5, 1, .small), (37, 1, .small), (47, 1, .small)])), (1, none), (5, none), (4, none), (5, none), (3, none), (3, none), (4, none), (6, none), (2, some (.lucas 2 [(2, 2, .two), (9547, 1, .small)])), (3, none), (3, some (.lucas 5 [(2, 6, .two), (3, 1, .small), (7, 1, .small), (29, 1, .small)])), (1, some (.lucas 22 [(2, 2, .two), (3, 1, .small), (17, 1, .small), (193, 1, .small)])), (3, none), (6, none), (5, none), (9, none), (1, none), (2, some (.lucas 3 [(2, 4, .two), (7, 1, .small), (373, 1, .small)])), (3, none), (1, none), (3, some (.lucas 2 [(2, 1, .two), (137, 1, .small), (157, 1, .small)])), (2, none)]),
  (30, 1531, [(1, none), (2, some (.lucas 7 [(2, 1, .two), (13, 2, .small), (131, 1, .small)])), (6, none), (1, some (.lucas 7 [(2, 6, .two), (3, 1, .small), (5, 1, .small), (47, 1, .small)])), (3, none), (17, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (79, 1, .small), (97, 1, .small)])), (3, some (.lucas 7 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (773, 1, .small)])), (3, none), (4, none), (9, some (.lucas 3 [(2, 6, .two), (5, 1, .small), (149, 1, .small)])), (5, none), (7, none), (2, none), (1, none), (2, none), (3, none), (4, some (.lucas 11 [(2, 2, .two), (3, 1, .small), (4231, 1, .small)])), (2, none), (1, some (.lucas 6 [(2, 1, .two), (3, 4, .small), (11, 1, .small), (29, 1, .small)])), (3, none), (6, none), (5, some (.lucas 6 [(2, 1, .two), (5, 2, .small), (1061, 1, .small)])), (1, none), (2, none), (1, none), (2, some (.lucas 2 [(2, 2, .two), (13729, 1, .small)])), (3, none), (6, none), (6, none), (4, none)]),
  (30, 1747, [(6, none), (3, none), (2, some (.lucas 6 [(2, 1, .two), (3, 2, .small), (5, 1, .small), (647, 1, .small)])), (3, none), (4, none), (2, none), (4, none), (2, none), (7, none), (2, none), (3, none), (1, none), (2, none), (3, some (.lucas 2 [(2, 1, .two), (3, 5, .small), (131, 1, .small)])), (1, none), (3, none), (5, none), (10, none), (3, none), (2, none), (1, none), (12, some (.lucas 2 [(2, 1, .two), (17, 1, .small), (1993, 1, .small)])), (2, none), (1, none), (5, none), (6, some (.lucas 10 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (1663, 1, .small)])), (1, none), (5, none), (4, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (5953, 1, .small)])), (3, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (2399, 1, .small)]))]),
  (30, 1997, [(3, none), (3, none), (9, none), (3, none), (2, none), (1, none), (6, some (.lucas 2 [(2, 2, .two), (19, 1, .small), (997, 1, .small)])), (5, none), (6, none), (4, some (.lucas 2 [(2, 1, .two), (3, 2, .small), (11, 1, .small), (17, 1, .small), (23, 1, .small)])), (8, none), (7, none), (3, none), (2, none), (1, none), (2, some (.lucas 5 [(2, 1, .two), (13, 2, .small), (239, 1, .small)])), (1, none), (5, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (2731, 1, .small)])), (6, none), (3, some (.lucas 14 [(2, 1, .two), (3, 2, .small), (5, 1, .small), (13, 1, .small), (71, 1, .small)])), (3, none), (9, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (7019, 1, .small)])), (1, none), (8, none), (1, none), (11, none), (3, none), (4, some (.lucas 11 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (17, 1, .small), (43, 1, .small)])), (3, none), (2, none)]),
  (30, 2237, [(1, none), (2, none), (4, none), (3, none), (5, none), (1, none), (5, none), (7, none), (5, none), (3, none), (6, none), (1, none), (2, some (.lucas 2 [(2, 1, .two), (48413, 1, (.lucas 2 [(2, 2, .two), (7, 2, .small), (13, 1, .small), (19, 1, .small)]))])), (1, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (2707, 1, .small)])), (5, none), (6, none), (1, none), (8, none), (1, some (.lucas 6 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (479, 1, .small)])), (3, none), (2, some (.lucas 6 [(2, 2, .two), (3, 1, .small), (13, 1, .small), (653, 1, .small)])), (1, none), (5, none), (4, none), (9, none), (12, none), (2, none), (3, some (.lucas 2 [(2, 1, .two), (3, 2, .small), (19, 1, .small), (311, 1, .small)])), (4, none), (8, some (.lucas 6 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (37, 1, .small), (97, 1, .small)]))]),
  (30, 2441, [(1, none), (2, none), (4, none), (8, none), (1, none), (2, some (.lucas 5 [(2, 2, .two), (3, 2, .small), (7, 1, .small), (443, 1, .small)])), (4, none), (3, some (.lucas 2 [(2, 1, .two), (56489, 1, (.lucas 3 [(2, 3, .two), (23, 1, .small), (307, 1, .small)]))])), (3, none), (2, some (.lucas 3 [(2, 3, .two), (31, 1, .small), (461, 1, .small)])), (6, none), (1, none), (11, none), (3, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (3251, 1, .small)])), (1, none), (3, none), (2, none), (3, none), (7, none), (3, some (.lucas 2 [(2, 2, .two), (5, 1, .small), (73, 1, .small), (83, 1, .small)])), (2, none), (1, none), (3, none), (2, none), (3, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (2969, 1, .small)])), (6, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (6967, 1, .small)])), (3, none), (3, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (23, 1, .small), (919, 1, .small)])), (7, none), (2, none)]),
  (30, 2693, [(3, none), (6, none), (4, none), (3, none), (2, some (.lucas 3 [(2, 3, .two), (16481, 1, .small)])), (13, none), (9, none), (5, none), (4, none), (2, none), (3, none), (1, none), (3, some (.lucas 2 [(2, 1, .two), (11, 2, .small), (569, 1, .small)])), (11, none), (6, none), (1, none), (8, none), (4, none), (2, none), (6, none), (7, none), (5, none), (1, none), (2, none), (4, some (.lucas 6 [(2, 1, .two), (3, 3, .small), (11, 1, .small), (13, 1, .small), (19, 1, .small)])), (3, none), (3, none), (2, some (.lucas 2 [(2, 1, .two), (269, 1, .small), (277, 1, .small)])), (1, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (24967, 1, .small)])), (2, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (25097, 1, .small)]))]),
  (30, 2917, [(3, none), (4, none), (2, none), (1, none), (3, none), (5, none), (1, none), (5, none), (4, none), (2, none), (7, none), (5, none), (6, none), (1, some (.lucas 17 [(2, 3, .two), (3, 2, .small), (5, 1, .small), (449, 1, .small)])), (3, some (.lucas 10 [(2, 1, .two), (3, 2, .small), (5, 2, .small), (19, 2, .small)])), (2, some (.lucas 2 [(2, 1, .two), (81629, 1, (.lucas 2 [(2, 2, .two), (20407, 1, .small)]))])), (1, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (5, 1, .small), (1823, 1, .small)])), (8, none), (7, none), (2, none), (3, none), (4, none), (3, none), (2, some (.lucas 5 [(2, 1, .two), (3, 1, .small), (28297, 1, (.lucas 5 [(2, 3, .two), (3, 3, .small), (131, 1, .small)]))])), (9, none), (4, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (28571, 1, (.lucas 2 [(2, 1, .two), (5, 1, .small), (2857, 1, .small)]))])), (5, none), (3, none), (3, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (4831, 1, .small)])), (4, none)]),
  (30, 3191, [(5, none), (6, none), (7, none), (2, none), (3, none), (3, none), (1, none), (14, some (.lucas 2 [(2, 1, .two), (90749, 1, (.lucas 2 [(2, 2, .two), (7, 2, .small), (463, 1, .small)]))])), (1, none), (5, some (.lucas 7 [(2, 1, .two), (5, 1, .small), (7, 1, .small), (2617, 1, .small)])), (4, none), (2, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (30817, 1, (.lucas 5 [(2, 5, .two), (3, 2, .small), (107, 1, .small)]))])), (7, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (4423, 1, .small)])), (2, none), (4, none), (6, none), (3, none), (6, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (31, 1, .small), (73, 1, .small)])), (2, none), (3, none), (10, none), (5, none), (1, none), (8, none), (13, none), (2, none), (1, none), (6, none), (3, none), (2, none)]),
  (30, 3449, [(6, none), (3, none), (4, none), (2, none), (4, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (977, 1, .small)])), (11, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (13, 1, .small), (1321, 1, .small)])), (1, none), (2, none), (1, none), (6, none), (14, none), (1, none), (3, none), (3, some (.lucas 5 [(2, 1, .two), (13, 1, .small), (29, 1, .small), (283, 1, .small)])), (3, some (.lucas 6 [(2, 2, .two), (3, 2, .small), (5953, 1, .small)])), (2, none), (3, none), (1, none), (6, none), (2, some (.lucas 3 [(2, 3, .two), (101, 1, .small), (271, 1, .small)])), (6, none), (1, none), (5, none), (1, none), (8, some (.lucas 7 [(2, 1, .two), (7, 1, .small), (13, 1, .small), (1229, 1, .small)])), (1, some (.lucas 5 [(2, 3, .two), (3, 1, .small), (7, 2, .small), (191, 1, .small)])), (8, none), (3, none), (10, some (.lucas 5 [(2, 1, .two), (3, 2, .small), (12637, 1, .small)])), (8, some (.lucas 7 [(2, 3, .two), (3, 1, .small), (31, 1, .small), (307, 1, .small)]))]),
  (30, 3671, [(4, none), (2, none), (1, none), (2, none), (1, none), (11, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (23, 1, .small), (1697, 1, .small)])), (4, none), (6, some (.lucas 7 [(2, 1, .two), (5, 1, .small), (7, 1, .small), (3373, 1, .small)])), (3, none), (5, none), (1, none), (2, none), (3, some (.lucas 5 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (19, 1, .small), (151, 1, .small)])), (1, some (.lucas 17 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (37, 1, .small), (109, 1, .small)])), (3, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (13, 1, .small), (89, 1, .small)])), (5, none), (1, none), (6, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (4099, 1, .small)])), (5, some (.lucas 3 [(2, 4, .two), (11, 1, .small), (23, 1, .small), (61, 1, .small)])), (1, none), (5, none), (7, none), (3, none), (2, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (2999, 1, .small)])), (3, none), (4, none), (3, some (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (607, 1, .small)])), (3, none), (8, some (.lucas 5 [(2, 1, .two), (128483, 1, (.lucas 2 [(2, 1, .two), (227, 1, .small), (283, 1, .small)]))])), (6, none)]),
  (30, 3917, [(1, none), (2, some (.lucas 3 [(2, 3, .two), (7, 1, .small), (4643, 1, .small)])), (7, none), (3, some (.lucas 3 [(2, 5, .two), (19, 1, .small), (431, 1, .small)])), (2, none), (4, none), (5, none), (4, none), (3, some (.lucas 5 [(2, 3, .two), (3, 3, .small), (1237, 1, .small)])), (3, none), (11, none), (3, none), (1, some (.lucas 5 [(2, 2, .two), (3, 2, .small), (7537, 1, .small)])), (5, some (.lucas 2 [(2, 2, .two), (5, 1, .small), (13619, 1, .small)])), (7, none), (2, none), (3, none), (9, none), (1, none), (5, none), (7, none), (2, none), (1, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (107, 1, .small), (439, 1, .small)])), (5, some (.lucas 3 [(2, 1, .two), (3, 3, .small), (13, 2, .small), (31, 1, .small)])), (7, none), (2, none), (4, none), (9, none), (2, none), (3, none)]),
  (30, 4157, [(1, none), (2, none), (3, none), (1, none), (6, some (.lucas 2 [(2, 1, .two), (5, 1, .small), (29473, 1, (.lucas 5 [(2, 5, .two), (3, 1, .small), (307, 1, .small)]))])), (2, none), (10, none), (11, none), (6, none), (1, some (.lucas 6 [(2, 1, .two), (3, 2, .small), (5, 2, .small), (23, 1, .small), (29, 1, .small)])), (2, none), (3, none), (3, none), (1, some (.lucas 19 [(2, 4, .two), (3, 4, .small), (5, 1, .small), (47, 1, .small)])), (3, none), (11, none), (1, some (.lucas 5 [(2, 5, .two), (3, 2, .small), (1069, 1, .small)])), (3, some (.lucas 2 [(2, 2, .two), (3, 3, .small), (2861, 1, .small)])), (8, none), (3, none), (6, none), (1, none), (3, none), (6, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (17, 1, .small), (619, 1, .small)])), (8, none), (1, none), (2, none), (3, none), (7, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (10711, 1, .small)])), (2, some (.lucas 10 [(2, 1, .two), (3, 1, .small), (223, 1, .small), (241, 1, .small)]))]),
  (30, 4423, [(1, some (.lucas 6 [(2, 1, .two), (3, 1, .small), (11, 1, .small), (4903, 1, .small)])), (9, some (.lucas 5 [(2, 1, .two), (11, 1, .small), (29, 1, .small), (509, 1, .small)])), (12, none), (5, some (.lucas 7 [(2, 1, .two), (7, 1, .small), (23357, 1, .small)])), (3, none), (1, none), (5, none), (1, none), (5, some (.lucas 6 [(2, 2, .two), (3, 4, .small), (13, 1, .small), (79, 1, .small)])), (1, none), (5, none), (3, none), (1, none), (5, none), (1, none), (5, none), (3, some (.lucas 31 [(2, 5, .two), (3, 1, .small), (7, 1, .small), (509, 1, .small)])), (4, none), (15, none), (5, none), (1, none), (5, none), (4, some (.lucas 7 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (2909, 1, .small)])), (3, none), (5, none), (9, some (.lucas 5 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (2099, 1, .small)])), (3, none), (6, none), (6, none), (1, none)]),
  (30, 4673, [(9, none), (3, none), (2, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (37, 1, .small), (271, 1, .small)])), (3, none), (3, none), (9, none), (1, some (.lucas 15 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (89, 1, .small), (137, 1, .small)])), (5, some (.lucas 5 [(2, 1, .two), (183503, 1, (.lucas 5 [(2, 1, .two), (11, 1, .small), (19, 1, .small), (439, 1, .small)]))])), (7, none), (3, none), (2, none), (1, none), (2, some (.lucas 10 [(2, 1, .two), (5, 1, .small), (37309, 1, (.lucas 7 [(2, 2, .two), (3, 1, .small), (3109, 1, .small)]))])), (12, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (31193, 1, (.lucas 5 [(2, 3, .two), (7, 1, .small), (557, 1, .small)]))])), (1, none), (6, some (.lucas 2 [(2, 2, .two), (131, 1, .small), (719, 1, .small)])), (3, some (.lucas 2 [(2, 2, .two), (5, 1, .small), (18899, 1, .small)])), (8, none), (4, none), (3, none), (3, none), (9, none), (8, some (.lucas 2 [(2, 1, .two), (7, 1, .small), (27527, 1, .small)])), (1, none), (2, none), (3, none), (1, none), (3, some (.lucas 2 [(2, 1, .two), (195809, 1, (.lucas 3 [(2, 5, .two), (29, 1, .small), (211, 1, .small)]))])), (3, none), (5, some (.lucas 13 [(2, 4, .two), (3, 2, .small), (7, 1, .small), (17, 1, .small), (23, 1, .small)]))]),
  (30, 4951, [(3, some (.lucas 6 [(2, 1, .two), (3, 1, .small), (13, 1, .small), (37, 1, .small), (137, 1, .small)])), (6, none), (6, none), (9, none), (1, none), (3, none), (2, none), (9, none), (4, none), (12, none), (2, none), (1, none), (2, none), (3, none), (1, none), (6, none), (2, none), (7, none), (15, none), (5, some (.lucas 7 [(2, 1, .two), (5, 1, .small), (41959, 1, (.lucas 6 [(2, 1, .two), (3, 4, .small), (7, 1, .small), (37, 1, .small)]))])), (3, none), (6, none), (7, some (.lucas 13 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (3529, 1, .small)])), (3, some (.lucas 5 [(2, 3, .two), (3, 1, .small), (11, 1, .small), (1609, 1, .small)])), (5, none), (6, none), (1, none), (2, some (.lucas 5 [(2, 1, .two), (67, 1, .small), (3209, 1, .small)])), (3, none), (4, none)]),
  (30, 5197, [(3, none), (5, none), (1, none), (2, none), (7, none), (3, some (.lucas 11 [(2, 3, .two), (3, 2, .small), (29, 1, .small), (211, 1, .small)])), (3, none), (2, some (.lucas 17 [(2, 1, .two), (5, 1, .small), (127, 1, .small), (349, 1, .small)])), (3, none), (1, none), (5, none), (1, none), (8, none), (6, none), (4, none), (9, none), (2, none), (3, none), (6, none), (1, some (.lucas 5 [(2, 1, .two), (3, 2, .small), (13, 2, .small), (151, 1, .small)])), (3, none), (3, none), (3, none), (14, none), (3, none), (7, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (11131, 1, .small)])), (2, none), (4, none), (5, none), (4, none)]),
  (30, 5471, [(6, some (.lucas 7 [(2, 1, .two), (237179, 1, (.lucas 2 [(2, 1, .two), (118589, 1, (.lucas 2 [(2, 2, .two), (23, 1, .small), (1289, 1, .small)]))]))])), (9, none), (2, none), (1, none), (2, some (.lucas 7 [(2, 1, .two), (7, 1, .small), (151, 1, .small), (227, 1, .small)])), (12, none), (6, some (.lucas 7 [(2, 4, .two), (3, 1, .small), (5, 1, .small), (2011, 1, .small)])), (3, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (80671, 1, (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (2689, 1, .small)]))])), (1, none), (8, some (.lucas 2 [(2, 2, .two), (5, 1, .small), (101, 1, .small), (241, 1, .small)])), (3, some (.lucas 11 [(2, 4, .two), (3, 1, .small), (7, 1, .small), (1453, 1, .small)])), (3, none), (7, none), (5, none), (7, none), (2, none), (15, none), (3, none), (3, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (11, 1, .small), (23, 1, .small), (47, 1, .small)])), (3, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (13, 1, .small), (6421, 1, .small)])), (4, none), (3, none), (2, some (.lucas 3 [(2, 3, .two), (19, 1, .small), (3323, 1, .small)])), (1, none), (6, some (.lucas 3 [(2, 4, .two), (53, 1, .small), (599, 1, .small)])), (3, none), (2, none), (1, none), (3, none), (11, none)]),
  (30, 5711, [(3, none), (1, none), (2, none), (9, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (19, 1, .small), (1523, 1, .small)])), (1, none), (2, none), (6, none), (1, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (5, 2, .small), (3511, 1, .small)])), (3, none), (2, none), (13, none), (3, none), (3, some (.lucas 5 [(2, 1, .two), (239, 1, .small), (1117, 1, .small)])), (2, some (.lucas 17 [(2, 1, .two), (5, 1, .small), (37, 1, .small), (1447, 1, .small)])), (4, none), (5, none), (16, none), (8, some (.lucas 5 [(2, 2, .two), (3, 1, .small), (23, 1, .small), (37, 1, .small), (53, 1, .small)])), (1, none), (3, none), (2, none), (1, none), (2, none), (1, none), (5, none), (7, none), (3, some (.lucas 17 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (3301, 1, .small)])), (2, none), (4, none), (5, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (5, 2, .small), (3727, 1, .small)]))]),
  (30, 5981, [(3, none), (10, none), (2, none), (1, some (.lucas 6 [(2, 1, .two), (3, 2, .small), (31391, 1, (.lucas 31 [(2, 1, .two), (5, 1, .small), (43, 1, .small), (73, 1, .small)]))])), (3, some (.lucas 2 [(2, 2, .two), (141637, 1, (.lucas 7 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (29, 1, .small), (37, 1, .small)]))])), (15, none), (2, none), (4, none), (5, none), (3, some (.lucas 19 [(2, 7, .two), (3, 1, .small), (5, 1, .small), (13, 1, .small), (23, 1, .small)])), (3, none), (4, none), (3, none), (6, some (.lucas 2 [(2, 1, .two), (11, 1, .small), (26371, 1, .small)])), (2, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (29, 1, .small), (3343, 1, .small)])), (3, some (.lucas 5 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (53, 1, .small), (131, 1, .small)])), (1, none), (3, none), (2, some (.lucas 2 [(2, 2, .two), (146953, 1, (.lucas 10 [(2, 3, .two), (3, 2, .small), (13, 1, .small), (157, 1, .small)]))])), (3, none), (1, none), (5, none), (1, none), (8, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (11, 1, .small), (1289, 1, .small)])), (3, none), (10, none), (2, none), (6, none), (7, none), (14, none)]),
  (30, 6247, [(3, none), (10, none), (2, none), (9, none), (4, some (.lucas 10 [(2, 3, .two), (3, 1, .small), (25523, 1, .small)])), (3, none), (2, none), (3, none), (7, none), (3, none), (3, some (.lucas 5 [(2, 1, .two), (307, 1, .small), (1013, 1, .small)])), (5, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (103, 1, .small), (1009, 1, .small)])), (1, none), (5, none), (6, none), (4, none), (5, none), (1, none), (5, none), (4, none), (6, none), (5, none), (12, none), (1, none), (2, none), (4, none), (3, none), (2, some (.lucas 3 [(2, 4, .two), (113, 1, .small), (359, 1, .small)])), (4, none), (9, none)]),
  (30, 6491, [(5, none), (3, none), (3, none), (1, none), (3, none), (5, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (43, 1, .small), (1283, 1, .small)])), (6, none), (1, none), (5, none), (3, none), (3, none), (3, none), (4, none), (3, some (.lucas 3 [(2, 3, .two), (84389, 1, (.lucas 2 [(2, 2, .two), (17, 2, .small), (73, 1, .small)]))])), (5, none), (3, none), (1, none), (3, none), (3, none), (3, some (.lucas 2 [(2, 1, .two), (37, 1, .small), (9257, 1, .small)])), (5, none), (4, some (.lucas 6 [(2, 2, .two), (3, 1, .small), (19, 1, .small), (3019, 1, .small)])), (12, none), (3, none), (11, none), (1, some (.lucas 14 [(2, 2, .two), (3, 1, .small), (29, 1, .small), (1997, 1, .small)])), (9, none), (2, none), (4, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (37, 1, .small), (1051, 1, .small)])), (5, none)]),
  (30, 6779, [(15, none), (4, none), (9, none), (2, none), (1, none), (5, none), (3, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (13, 1, .small), (17, 1, .small), (269, 1, .small)])), (1, none), (3, none), (2, none), (9, none), (4, none), (6, some (.lucas 2 [(2, 1, .two), (7, 1, .small), (51683, 1, (.lucas 2 [(2, 1, .two), (25841, 1, .small)]))])), (9, none), (8, none), (3, none), (1, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (121727, 1, (.lucas 5 [(2, 1, .two), (11, 2, .small), (503, 1, .small)]))])), (6, some (.lucas 6 [(2, 1, .two), (3, 4, .small), (4519, 1, .small)])), (3, none), (5, none), (1, none), (5, none), (1, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (19, 1, .small), (73, 1, .small), (89, 1, .small)])), (3, none), (5, some (.lucas 3 [(2, 4, .two), (46507, 1, (.lucas 2 [(2, 1, .two), (3, 1, .small), (23, 1, .small), (337, 1, .small)]))])), (7, some (.lucas 5 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (13, 1, .small), (683, 1, .small)])), (2, none), (12, none), (1, none), (8, none)]),
  (30, 7013, [(1, none), (5, none), (1, none), (5, none), (10, none), (2, some (.lucas 5 [(2, 1, .two), (3, 4, .small), (7, 1, .small), (673, 1, .small)])), (1, none), (2, none), (4, none), (8, none), (3, none), (3, none), (1, none), (6, none), (8, none), (4, none), (2, none), (3, none), (15, none), (1, none), (5, none), (1, none), (3, none), (2, some (.lucas 5 [(2, 3, .two), (3, 2, .small), (61, 1, .small), (181, 1, .small)])), (3, none), (3, none), (4, none), (3, none), (2, none), (6, none)]),
  (30, 7309, [(3, some (.lucas 5 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (9613, 1, .small)])), (4, none), (6, none), (2, none), (7, some (.lucas 7 [(2, 1, .two), (3, 4, .small), (47, 1, .small), (107, 1, .small)])), (6, some (.lucas 2 [(2, 1, .two), (3, 2, .small), (45361, 1, (.lucas 11 [(2, 4, .two), (3, 4, .small), (5, 1, .small), (7, 1, .small)]))])), (5, some (.lucas 5 [(2, 1, .two), (101, 1, .small), (4051, 1, .small)])), (12, none), (3, none), (6, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (23, 1, .small), (47, 1, .small), (127, 1, .small)])), (3, none), (1, none), (11, none), (4, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (41, 1, .small), (563, 1, .small)])), (9, none), (5, some (.lucas 2 [(2, 2, .two), (208657, 1, (.lucas 5 [(2, 4, .two), (3, 4, .small), (7, 1, .small), (23, 1, .small)]))])), (3, none), (7, none), (2, none), (1, none), (3, some (.lucas 7 [(2, 4, .two), (3, 1, .small), (17579, 1, .small)])), (5, none), (4, none), (3, none), (2, some (.lucas 7 [(2, 1, .two), (7, 1, .small), (11, 1, .small), (5527, 1, .small)])), (3, none), (15, none), (7, none), (5, none), (1, none)]),
  (30, 7577, [(6, none), (5, none), (1, none), (8, some (.lucas 2 [(2, 1, .two), (43, 1, .small), (10091, 1, .small)])), (1, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (11, 1, .small), (13177, 1, .small)])), (9, none), (12, none), (9, some (.lucas 2 [(2, 1, .two), (7, 1, .small), (101, 1, .small), (619, 1, .small)])), (3, none), (8, none), (9, none), (3, none), (1, none), (9, some (.lucas 13 [(2, 1, .two), (5, 1, .small), (88651, 1, (.lucas 3 [(2, 1, .two), (3, 2, .small), (5, 2, .small), (197, 1, .small)]))])), (2, none), (3, none), (1, none), (5, none), (4, none), (5, none), (3, none), (3, none), (4, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (11, 1, .small), (37, 2, .small)])), (2, none), (3, none), (1, none), (5, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (75931, 1, (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (2531, 1, .small)]))])), (1, none), (6, none), (2, none)]),
  (30, 7853, [(3, some (.lucas 6 [(2, 2, .two), (3, 2, .small), (25523, 1, .small)])), (3, none), (1, none), (6, none), (2, none), (7, none), (9, none), (2, none), (3, none), (10, none), (2, none), (4, none), (3, none), (2, some (.lucas 3 [(2, 3, .two), (117989, 1, (.lucas 2 [(2, 2, .two), (13, 1, .small), (2269, 1, .small)]))])), (4, none), (2, none), (7, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (158293, 1, (.lucas 2 [(2, 2, .two), (3, 2, .small), (4397, 1, .small)]))])), (3, none), (2, none), (7, none), (6, none), (2, none), (1, none), (15, none), (2, none), (12, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (11, 1, .small), (14657, 1, .small)])), (3, none), (3, none), (6, none), (6, none)]),
  (30, 8123, [(7, some (.lucas 2 [(2, 1, .two), (3, 2, .small), (233, 2, .small)])), (3, none), (2, none), (1, none), (2, none), (9, none), (3, none), (6, none), (4, none), (3, none), (2, none), (6, none), (1, none), (6, none), (15, some (.lucas 6 [(2, 1, .two), (3, 1, .small), (127, 1, .small), (1319, 1, .small)])), (8, none), (1, none), (3, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (56171, 1, (.lucas 2 [(2, 1, .two), (5, 1, .small), (41, 1, .small), (137, 1, .small)]))])), (11, none), (7, some (.lucas 2 [(2, 2, .two), (3, 4, .small), (13, 1, .small), (241, 1, .small)])), (3, none), (5, none), (6, none), (3, none), (1, none), (2, none), (4, none), (5, some (.lucas 7 [(2, 1, .two), (515639, 1, (.lucas 11 [(2, 1, .two), (311, 1, .small), (829, 1, .small)]))])), (3, some (.lucas 6 [(2, 2, .two), (3, 2, .small), (28703, 1, (.lucas 5 [(2, 1, .two), (113, 1, .small), (127, 1, .small)]))])), (3, none)]),
  (30, 8419, [(12, none), (7, none), (3, none), (2, none), (4, none), (6, none), (9, none), (5, none), (1, none), (5, some (.lucas 2 [(2, 1, .two), (5, 1, .small), (71, 1, .small), (1487, 1, .small)])), (1, none), (2, some (.lucas 19 [(2, 4, .two), (3, 1, .small), (71, 1, .small), (311, 1, .small)])), (3, none), (10, some (.lucas 7 [(2, 4, .two), (3, 4, .small), (821, 1, .small)])), (3, none), (2, none), (7, none), (2, none), (1, none), (2, some (.lucas 2 [(2, 2, .two), (439, 1, .small), (613, 1, .small)])), (7, none), (3, none), (6, none), (12, none), (5, some (.lucas 3 [(2, 3, .two), (135851, 1, (.lucas 2 [(2, 1, .two), (5, 2, .small), (11, 1, .small), (13, 1, .small), (19, 1, .small)]))])), (3, none), (4, none), (5, none), (1, none), (15, none)]),
  (30, 8689, [(2, some (.lucas 3 [(2, 3, .two), (7, 1, .small), (67, 1, .small), (293, 1, .small)])), (3, some (.lucas 3 [(2, 1, .two), (3, 4, .small), (13, 1, .small), (523, 1, .small)])), (1, none), (6, some (.lucas 3 [(2, 4, .two), (19, 1, .small), (3637, 1, .small)])), (2, none), (7, none), (3, none), (17, none), (6, none), (4, none), (3, none), (5, none), (1, none), (2, some (.lucas 13 [(2, 1, .two), (5, 3, .small), (4507, 1, .small)])), (10, none), (5, none), (4, none), (8, none), (1, none), (5, none), (7, none), (2, none), (1, none), (6, none), (3, some (.lucas 2 [(2, 1, .two), (5, 1, .small), (115021, 1, (.lucas 2 [(2, 2, .two), (3, 4, .small), (5, 1, .small), (71, 1, .small)]))])), (8, none), (3, none), (4, none), (2, none), (4, none)]),
  (30, 8941, [(2, none), (3, some (.lucas 6 [(2, 1, .two), (3, 1, .small), (29, 1, .small), (37, 1, .small), (181, 1, .small)])), (4, none), (3, some (.lucas 2 [(2, 1, .two), (7, 1, .small), (19, 1, .small), (4397, 1, .small)])), (3, none), (6, some (.lucas 10 [(2, 4, .two), (3, 1, .small), (37, 1, .small), (661, 1, .small)])), (3, none), (2, some (.lucas 3 [(2, 5, .two), (36821, 1, (.lucas 2 [(2, 2, .two), (5, 1, .small), (7, 1, .small), (263, 1, .small)]))])), (3, none), (3, none), (4, none), (9, some (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (73, 1, .small), (271, 1, .small)])), (2, some (.lucas 19 [(2, 1, .two), (5, 2, .small), (17, 1, .small), (1399, 1, .small)])), (10, none), (2, none), (6, none), (1, none), (5, none), (3, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (100189, 1, (.lucas 2 [(2, 2, .two), (3, 2, .small), (11, 2, .small), (23, 1, .small)]))])), (1, none), (5, none), (6, some (.lucas 5 [(2, 1, .two), (3, 2, .small), (239, 1, .small), (281, 1, .small)])), (1, some (.lucas 3 [(2, 1, .two), (3, 3, .small), (41, 1, .small), (547, 1, .small)])), (2, none), (10, none), (3, some (.lucas 2 [(2, 2, .two), (304417, 1, (.lucas 15 [(2, 5, .two), (3, 2, .small), (7, 1, .small), (151, 1, .small)]))])), (15, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (11, 1, .small), (61, 1, .small), (101, 1, .small)])), (3, none), (2, some (.lucas 6 [(2, 3, .two), (5, 1, .small), (127, 1, .small), (241, 1, .small)])), (4, none)]),
  (30, 9209, [(5, none), (6, none), (3, none), (1, none), (14, none), (1, none), (3, none), (2, none), (1, none), (8, none), (6, none), (1, none), (3, none), (5, none), (4, none), (12, none), (6, none), (3, none), (9, some (.lucas 6 [(2, 3, .two), (5, 1, .small), (31723, 1, (.lucas 3 [(2, 1, .two), (3, 1, .small), (17, 1, .small), (311, 1, .small)]))])), (3, none), (2, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (373, 1, .small), (569, 1, .small)])), (7, none), (3, none), (2, none), (6, some (.lucas 6 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (31, 1, .small), (197, 1, .small)])), (4, none), (3, none), (6, some (.lucas 3 [(2, 3, .two), (161159, 1, (.lucas 11 [(2, 1, .two), (19, 1, .small), (4241, 1, .small)]))])), (2, none), (3, none)]),
  (30, 9463, [(6, none), (3, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (113, 1, .small), (383, 1, .small)])), (6, none), (1, none), (8, none), (10, none), (2, none), (1, none), (5, none), (9, none), (4, none), (2, none), (7, none), (2, none), (1, none), (3, none), (11, none), (3, none), (7, some (.lucas 5 [(2, 1, .two), (3, 2, .small), (191, 1, .small), (389, 1, .small)])), (3, some (.lucas 6 [(2, 1, .two), (5, 1, .small), (11, 1, .small), (19, 1, .small), (641, 1, .small)])), (3, none), (5, none), (3, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (32063, 1, (.lucas 5 [(2, 1, .two), (17, 1, .small), (23, 1, .small), (41, 1, .small)]))])), (1, none), (5, none), (1, none), (2, none), (1, none), (11, some (.lucas 47 [(2, 1, .two), (5, 1, .small), (103, 1, .small), (1321, 1, .small)])), (1, none)]),
  (30, 9743, [(2, none), (3, none), (3, none), (6, none), (3, none), (7, none), (5, none), (6, none), (3, none), (4, none), (2, none), (18, none), (7, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (38707, 1, (.lucas 2 [(2, 1, .two), (3, 1, .small), (6451, 1, .small)]))])), (6, some (.lucas 3 [(2, 5, .two), (53, 1, .small), (823, 1, .small)])), (3, none), (2, none), (3, none), (1, none), (6, none), (3, none), (6, none), (8, none), (1, none), (5, none), (4, none), (11, none), (1, none), (6, none), (3, some (.lucas 2 [(2, 1, .two), (163, 1, .small), (4391, 1, .small)])), (2, none)]),
  (30, 10037, [(3, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (17, 1, .small), (14081, 1, .small)])), (9, some (.lucas 5 [(2, 1, .two), (3, 1, .small), (347, 1, .small), (691, 1, .small)])), (1, none), (6, some (.lucas 2 [(2, 2, .two), (5, 1, .small), (72173, 1, (.lucas 2 [(2, 2, .two), (18043, 1, .small)]))])), (3, none), (2, none), (6, none), (4, none), (3, some (.lucas 2 [(2, 1, .two), (3, 2, .small), (11, 1, .small), (7351, 1, .small)])), (6, none), (2, none), (3, none), (6, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (6977, 1, .small)])), (3, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (122299, 1, (.lucas 2 [(2, 1, .two), (3, 1, .small), (11, 1, .small), (17, 1, .small), (109, 1, .small)]))])), (1, none), (6, some (.lucas 5 [(2, 1, .two), (29, 1, .small), (53, 1, .small), (479, 1, .small)])), (6, none), (2, none), (7, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (123311, 1, (.lucas 11 [(2, 1, .two), (5, 1, .small), (11, 1, .small), (19, 1, .small), (59, 1, .small)]))])), (3, none), (8, none), (3, none), (1, none), (5, none), (4, none), (9, none), (3, none), (17, none), (1, none), (14, none)]),
  (30, 10289, [(1, some (.lucas 10 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (19, 1, .small), (31, 1, .small), (61, 1, .small)])), (11, none), (3, none), (1, some (.lucas 10 [(2, 3, .two), (3, 2, .small), (21061, 1, .small)])), (5, some (.lucas 5 [(2, 1, .two), (759431, 1, (.lucas 7 [(2, 1, .two), (5, 1, .small), (7, 1, .small), (19, 1, .small), (571, 1, .small)]))])), (6, none), (1, none), (3, some (.lucas 2 [(2, 1, .two), (7, 1, .small), (41, 1, .small), (2659, 1, .small)])), (2, none), (4, none), (11, none), (3, none), (1, none), (5, none), (4, none), (2, none), (3, none), (4, none), (2, none), (6, none), (9, none), (6, none), (10, none), (2, none), (3, none), (3, none), (4, none), (2, some (.lucas 3 [(2, 3, .two), (197009, 1, (.lucas 3 [(2, 4, .two), (7, 1, .small), (1759, 1, .small)]))])), (1, none), (8, none)]),
  (30, 10597, [(6, none), (1, none), (5, none), (4, none), (5, none), (1, none), (2, none), (3, none), (7, none), (6, none), (11, none), (4, none), (14, some (.lucas 17 [(2, 1, .two), (5, 2, .small), (13, 2, .small), (191, 1, .small)])), (1, some (.lucas 5 [(2, 3, .two), (3, 2, .small), (11, 1, .small), (13, 1, .small), (157, 1, .small)])), (2, none), (10, none), (2, none), (1, none), (2, none), (7, none), (5, none), (6, none), (1, none), (6, none), (8, none), (1, some (.lucas 5 [(2, 1, .two), (3, 2, .small), (13, 1, .small), (7039, 1, .small)])), (14, none), (4, none), (11, none), (4, none)]),
  (30, 10867, [(2, none), (3, none), (3, none), (7, none), (2, none), (4, none), (6, some (.lucas 5 [(2, 1, .two), (837731, 1, (.lucas 2 [(2, 1, .two), (5, 1, .small), (83773, 1, (.lucas 5 [(2, 2, .two), (3, 2, .small), (13, 1, .small), (179, 1, .small)]))]))])), (3, none), (3, some (.lucas 5 [(2, 1, .two), (3, 3, .small), (31123, 1, (.lucas 3 [(2, 1, .two), (3, 2, .small), (7, 1, .small), (13, 1, .small), (19, 1, .small)]))])), (2, some (.lucas 29 [(2, 1, .two), (17, 1, .small), (31, 1, .small), (1597, 1, .small)])), (10, none), (2, none), (9, none), (1, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (97, 2, .small)])), (6, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (5, 1, .small), (47, 1, .small), (401, 1, .small)])), (3, some (.lucas 3 [(2, 4, .two), (89, 1, .small), (1193, 1, .small)])), (2, none), (3, none), (7, none), (9, none), (5, none), (4, none), (5, none), (16, none), (3, none), (5, some (.lucas 3 [(2, 3, .two), (7, 1, .small), (30803, 1, (.lucas 2 [(2, 1, .two), (15401, 1, .small)]))])), (3, none), (3, none), (1, none), (3, none)]),
  (30, 11161, [(8, none), (3, none), (1, none), (6, none), (3, some (.lucas 2 [(2, 1, .two), (7, 1, .small), (124907, 1, (.lucas 2 [(2, 1, .two), (19, 2, .small), (173, 1, .small)]))])), (14, none), (1, none), (5, none), (4, none), (8, none), (3, none), (4, none), (3, none), (5, none), (12, none), (10, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (43, 1, .small), (2297, 1, .small)])), (5, none), (1, none), (5, none), (1, none), (6, none), (2, none), (3, none), (10, none), (2, none), (1, none), (6, none), (9, none), (5, none), (1, none)]),
  (30, 11467, [(5, none), (1, none), (2, none), (10, none), (8, none), (13, none), (2, none), (4, none), (3, none), (2, none), (6, none), (3, none), (4, none), (6, none), (6, none), (3, none), (2, none), (4, none), (11, some (.lucas 3 [(2, 2, .two), (5, 1, .small), (17, 3, .small), (19, 1, .small)])), (1, none), (8, none), (7, none), (5, none), (3, none), (6, none), (6, none), (7, none), (3, none), (2, some (.lucas 3 [(2, 6, .two), (29599, 1, (.lucas 13 [(2, 1, .two), (3, 1, .small), (4933, 1, .small)]))])), (10, none)]),
  (30, 11783, [(2, none), (6, none), (3, none), (1, some (.lucas 7 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (15901, 1, .small)])), (3, some (.lucas 2 [(2, 1, .two), (5, 1, .small), (191089, 1, (.lucas 7 [(2, 4, .two), (3, 2, .small), (1327, 1, .small)]))])), (3, none), (8, none), (4, none), (11, none), (1, none), (14, none), (4, none), (3, none), (2, some (.lucas 2 [(2, 1, .two), (31, 1, .small), (31223, 1, (.lucas 5 [(2, 1, .two), (67, 1, .small), (233, 1, .small)]))])), (10, none), (2, some (.lucas 2 [(2, 2, .two), (485347, 1, (.lucas 3 [(2, 1, .two), (3, 1, .small), (23, 1, .small), (3517, 1, .small)]))])), (6, some (.lucas 29 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (7, 1, .small), (1543, 1, .small)])), (12, none), (10, none), (2, none), (4, none), (5, none), (1, some (.lucas 11 [(2, 3, .two), (3, 2, .small), (5, 1, .small), (13, 1, .small), (419, 1, .small)])), (8, none), (1, none), (6, none), (6, none), (17, none), (1, none), (2, none)]),
  (30, 12041, [(3, none), (6, none), (3, none), (3, none), (4, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (19, 1, .small), (17497, 1, .small)])), (3, none), (2, none), (1, some (.lucas 2 [(2, 2, .two), (3, 2, .small), (7, 1, .small), (7949, 1, .small)])), (3, none), (12, some (.lucas 5 [(2, 1, .two), (17, 1, .small), (59083, 1, (.lucas 2 [(2, 1, .two), (3, 1, .small), (43, 1, .small), (229, 1, .small)]))])), (2, none), (10, none), (5, some (.lucas 3 [(2, 5, .two), (11, 2, .small), (521, 1, .small)])), (3, some (.lucas 5 [(2, 3, .two), (3, 1, .small), (41, 1, .small), (2053, 1, .small)])), (3, none), (7, none), (2, none), (3, none), (3, none), (1, some (.lucas 5 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (79, 1, .small), (307, 1, .small)])), (6, none), (3, some (.lucas 3 [(2, 3, .two), (255371, 1, (.lucas 6 [(2, 1, .two), (5, 1, .small), (25537, 1, .small)]))])), (5, none), (1, none), (5, none), (3, none), (10, none), (2, none), (13, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (15629, 1, .small)])), (2, none)]),
  (30, 12323, [(1, none), (3, some (.lucas 3 [(2, 5, .two), (41, 1, .small), (1579, 1, .small)])), (11, none), (1, some (.lucas 6 [(2, 1, .two), (3, 2, .small), (131, 1, .small), (881, 1, .small)])), (12, some (.lucas 3 [(2, 5, .two), (7, 1, .small), (37, 1, .small), (251, 1, .small)])), (2, none), (3, none), (1, none), (2, none), (3, none), (12, none), (3, none), (4, none), (2, none), (1, none), (17, none), (3, none), (4, none), (8, some (.lucas 3 [(2, 4, .two), (41, 1, .small), (53, 1, .small), (61, 1, .small)])), (6, none), (1, none), (5, none), (1, none), (5, none), (3, none), (4, none), (2, none), (4, none), (6, none), (11, none)]),
  (30, 12577, [(3, none), (7, none), (2, none), (13, none), (2, none), (1, none), (6, none), (5, none), (4, none), (2, none), (4, none), (6, none), (2, none), (7, none), (3, none), (8, some (.lucas 7 [(2, 1, .two), (7, 2, .small), (11, 1, .small), (13, 1, .small), (157, 1, .small)])), (3, none), (4, none), (2, none), (3, some (.lucas 17 [(2, 4, .two), (3, 1, .small), (5, 1, .small), (13, 1, .small), (709, 1, .small)])), (3, none), (4, none), (3, some (.lucas 6 [(2, 1, .two), (23, 1, .small), (53, 1, .small), (911, 1, .small)])), (5, none), (6, none), (1, some (.lucas 3 [(2, 1, .two), (3, 2, .small), (123887, 1, (.lucas 5 [(2, 1, .two), (7, 1, .small), (8849, 1, .small)]))])), (3, none), (3, none), (8, some (.lucas 2 [(2, 1, .two), (1119473, 1, (.lucas 3 [(2, 4, .two), (31, 1, .small), (37, 1, .small), (61, 1, .small)]))])), (4, none)]),
  (30, 12853, [(3, some (.lucas 3 [(2, 6, .two), (7, 1, .small), (5011, 1, .small)])), (3, some (.lucas 3 [(2, 3, .two), (19, 1, .small), (23, 1, .small), (643, 1, .small)])), (6, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (11, 1, .small), (19, 1, .small), (359, 1, .small)])), (5, none), (1, some (.lucas 31 [(2, 1, .two), (3, 3, .small), (5, 1, .small), (13, 1, .small), (643, 1, .small)])), (3, none), (9, none), (2, some (.lucas 3 [(2, 5, .two), (13, 2, .small), (419, 1, .small)])), (3, none), (3, none), (3, none), (6, none), (9, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (103, 1, .small), (3691, 1, .small)])), (4, none), (3, none), (5, none), (4, none), (9, none), (2, none), (7, some (.lucas 2 [(2, 1, .two), (3, 2, .small), (79, 1, .small), (1619, 1, .small)])), (3, none), (9, none), (5, none), (4, none), (5, none), (6, none), (1, none), (3, none), (6, none), (6, some (.lucas 12 [(2, 1, .two), (3, 1, .small), (5, 2, .small), (15551, 1, .small)]))]),
  (30, 13127, [(18, none), (2, none), (3, none), (4, none), (2, none), (3, none), (1, none), (2, none), (9, none), (6, none), (3, none), (4, none), (3, none), (3, none), (2, none), (9, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (41, 1, .small), (47, 1, .small), (103, 1, .small)])), (1, none), (2, none), (1, some (.lucas 2 [(2, 1, .two), (3, 1, .small), (53, 1, .small), (73, 1, .small), (103, 1, .small)])), (12, none), (2, none), (3, none), (3, none), (7, none), (15, none), (3, none), (2, none), (3, none), (6, none), (3, none)]),
  (30, 13421, [(10, none), (2, none), (4, none), (2, none), (4, none), (3, none), (3, none), (2, none), (15, none), (1, none), (5, none), (6, none), (4, none), (5, some (.lucas 7 [(2, 1, .two), (5, 2, .small), (11, 1, .small), (67, 2, .small)])), (4, none), (12, none), (3, none), (6, none), (2, none), (7, none), (2, none), (3, none), (1, none), (14, none), (7, none), (8, none), (1, none), (6, none), (3, none), (2, none)]),
  (30, 13711, [(10, none), (5, some (.lucas 3 [(2, 3, .two), (5, 2, .small), (73, 1, .small), (173, 1, .small)])), (3, none), (3, none), (3, none), (4, none), (5, none), (6, none), (7, none), (5, none), (7, none), (8, none), (7, none), (5, none), (7, none), (3, none), (8, none), (3, none), (4, none), (3, none), (8, none), (10, none), (5, none), (1, none), (3, none), (2, none), (1, none), (2, none), (6, none), (1, none)]),
  (30, 13999, [(5, none), (1, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (5, 1, .small), (71, 1, .small), (1231, 1, .small)])), (3, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (17, 2, .small), (757, 1, .small)])), (11, none), (3, none), (1, none), (2, some (.lucas 2 [(2, 2, .two), (659563, 1, (.lucas 3 [(2, 1, .two), (3, 1, .small), (37, 1, .small), (2971, 1, .small)]))])), (9, none), (4, none), (5, none), (4, none), (11, none), (1, none), (5, none), (9, none), (7, none), (2, none), (1, none), (2, none), (9, none), (1, none), (2, none), (3, none), (4, none), (5, none), (1, none), (15, some (.lucas 7 [(2, 1, .two), (3, 5, .small), (5563, 1, .small)])), (2, none), (15, none), (1, none)]),
  (30, 14341, [(5, none), (1, none), (9, none), (2, none), (9, none), (3, none), (7, none), (5, none), (1, none), (2, none), (10, none), (18, none), (3, some (.lucas 3 [(2, 6, .two), (13, 1, .small), (3313, 1, .small)])), (2, none), (3, none), (7, none), (2, none), (10, none), (5, none), (7, none), (11, none), (3, none), (1, none), (15, none), (6, none), (5, none), (9, none), (1, none), (2, none), (7, none)]),
  (18, 14519, [(3, none), (11, none), (9, none), (1, none), (6, none), (3, none), (2, none), (4, none), (2, none), (4, none), (3, none), (5, none), (1, some (.lucas 3 [(2, 1, .two), (3, 1, .small), (7, 1, .small), (251, 1, .small), (271, 1, .small)])), (6, none), (9, none), (5, none), (7, none), (8, some (.lucas 2 [(2, 2, .two), (3, 1, .small), (71, 1, .small), (3373, 1, .small)]))])
]

private lemma count_prime_3 : Nat.count Nat.Prime 3 = 1 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma pBlocks_ok : checkPBlocks 2 3 14519 pBlocks tTable = true := rfl

private lemma tTable_ok : ∀ t ∈ tTable, OMA.S_oeis_a235613.T t :=
  checkPBlocks_sound pBlocks 2 3 14519 tTable
    (by omega) (by omega) (by omega) (by decide) count_prime_3 pBlocks_ok

private def lookupT (i : ℕ) : List ℕ → Option ℕ
  | [] => none
  | x :: xs => match i with | 0 => some x | j + 1 => lookupT j xs

private lemma lookupT_mem : ∀ (L : List ℕ) (i x : ℕ), lookupT i L = some x → x ∈ L
  | [], _, _, h => by simp [lookupT] at h
  | a :: xs, 0, x, h => by dsimp only [lookupT] at h; cases h; exact List.mem_cons_self
  | a :: xs, j + 1, x, h => by dsimp only [lookupT] at h; exact List.mem_cons_of_mem a (lookupT_mem xs j x h)

private def checkRow (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (i1, i2) :: rest =>
    match lookupT i1 tTable, lookupT i2 tTable with
    | some k, some m =>
      match Nat.ble k m && Nat.beq (Nat.add k m) n with
      | false => false
      | true => checkRow (Nat.add n 1) rest
    | _, _ => false

private lemma checkRow_sound :
    ∀ (L : List (ℕ × ℕ)) (n : ℕ), checkRow n L = true →
      ∀ j, n ≤ j → j < n + L.length →
        ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = j ∧ OMA.S_oeis_a235613.T k ∧ OMA.S_oeis_a235613.T m
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | (i1, i2) :: rest, n, h, j, hj1, hj2 => by
    dsimp only [checkRow] at h
    cases h1 : lookupT i1 tTable with
    | none => rw [h1] at h; exact Bool.noConfusion h
    | some k =>
      cases h2 : lookupT i2 tTable with
      | none => rw [h1, h2] at h; exact Bool.noConfusion h
      | some m =>
        rw [h1, h2] at h; dsimp only at h
        cases hok : (Nat.ble k m && Nat.beq (Nat.add k m) n) <;> rw [hok] at h
        · dsimp only at h; exact Bool.noConfusion h
        · dsimp only at h
          by_cases hjn : j = n
          · subst hjn
            simp only [Bool.and_eq_true] at hok
            have hTk := tTable_ok k (lookupT_mem tTable i1 k h1)
            have hTm := tTable_ok m (lookupT_mem tTable i2 m h2)
            exact ⟨k, m, hTk.1, Nat.le_of_ble_eq_true hok.1, Nat.eq_of_beq_eq_true hok.2, hTk, hTm⟩
          · simp only [List.length_cons] at hj2
            exact checkRow_sound rest (n + 1) (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)

private def checkBlocks (n : ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (cnt, L) :: rest =>
    match Nat.beq L.length cnt with
    | false => false
    | true =>
      match checkRow n L with
      | false => false
      | true => checkBlocks (Nat.add n cnt) rest

private lemma checkBlocks_sound :
    ∀ (B : List (ℕ × List (ℕ × ℕ))) (n tot : ℕ),
      (B.map (fun b => b.1)).sum = tot →
      checkBlocks n B = true →
      ∀ j, n ≤ j → j < n + tot →
        ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = j ∧ OMA.S_oeis_a235613.T k ∧ OMA.S_oeis_a235613.T m
  | [], n, tot, htot, _, j, h1, h2 => by simp only [List.map_nil, List.sum_nil] at htot; omega
  | (cnt, L) :: rest, n, tot, htot, h, j, h1, h2 => by
    dsimp only [checkBlocks] at h
    cases hlen : Nat.beq L.length cnt <;> rw [hlen] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hrow : checkRow n L <;> rw [hrow] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        have hL : L.length = cnt := Nat.eq_of_beq_eq_true hlen
        simp only [List.map_cons, List.sum_cons] at htot
        by_cases hj : j < n + cnt
        · exact checkRow_sound L n hrow j h1 (by omega)
        · exact checkBlocks_sound rest (n + cnt) (tot - cnt) (by omega)
            (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)

private def witnessBlocks : List (ℕ × List (ℕ × ℕ)) := [
  (50, [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (3, 5), (4, 5), (4, 6), (5, 5), (5, 6), (6, 6), (5, 7), (6, 7), (4, 9), (7, 7), (6, 8), (6, 9), (7, 8), (7, 9), (6, 10), (8, 8), (8, 9), (9, 9), (7, 12), (8, 10), (9, 10), (9, 11), (9, 12), (10, 10), (10, 11), (11, 11), (11, 12), (12, 12), (12, 13), (13, 13), (8, 16), (10, 14), (11, 14), (12, 14), (13, 14), (13, 15), (12, 16), (13, 16), (9, 18), (14, 14), (14, 15)]),
  (50, [(15, 15), (14, 16), (15, 16), (13, 18), (16, 16), (13, 20), (14, 17), (15, 17), (14, 18), (16, 17), (15, 19), (16, 18), (16, 19), (16, 20), (17, 17), (13, 24), (17, 18), (17, 19), (18, 18), (18, 19), (19, 19), (19, 20), (20, 20), (18, 21), (19, 21), (20, 21), (18, 22), (19, 22), (21, 21), (20, 23), (18, 24), (21, 22), (21, 23), (17, 25), (22, 22), (22, 23), (23, 23), (20, 25), (22, 24), (23, 24), (21, 25), (21, 26), (24, 24), (22, 25), (23, 25), (23, 26), (20, 29), (24, 25), (24, 26), (21, 29)]),
  (50, [(17, 31), (24, 27), (25, 25), (25, 26), (26, 26), (24, 28), (25, 27), (26, 27), (21, 32), (22, 30), (27, 27), (26, 28), (26, 29), (24, 30), (27, 28), (27, 29), (17, 34), (18, 33), (28, 28), (28, 29), (29, 29), (26, 32), (27, 30), (27, 31), (27, 32), (22, 33), (28, 30), (29, 30), (29, 31), (29, 32), (24, 34), (24, 35), (20, 38), (24, 36), (30, 30), (30, 31), (31, 31), (31, 32), (32, 32), (27, 34), (27, 35), (14, 45), (28, 33), (29, 33), (29, 34), (29, 35), (28, 36), (29, 36), (29, 37), (26, 39)]),
  (50, [(30, 33), (31, 33), (32, 33), (32, 34), (32, 35), (31, 36), (32, 36), (32, 37), (27, 41), (28, 40), (29, 40), (25, 42), (28, 41), (30, 38), (31, 38), (32, 38), (33, 33), (33, 34), (34, 34), (34, 35), (35, 35), (34, 36), (35, 36), (35, 37), (36, 36), (36, 37), (37, 37), (30, 42), (31, 42), (33, 38), (34, 38), (35, 38), (35, 39), (36, 38), (37, 38), (37, 39), (33, 41), (36, 40), (37, 40), (29, 46), (36, 41), (37, 41), (38, 38), (38, 39), (39, 39), (35, 42), (38, 40), (39, 40), (37, 42), (38, 41)]),
  (50, [(40, 40), (34, 45), (36, 44), (40, 41), (36, 45), (37, 45), (41, 41), (39, 42), (38, 43), (39, 43), (40, 42), (38, 44), (40, 43), (41, 42), (39, 45), (41, 43), (36, 46), (40, 45), (41, 44), (36, 47), (42, 42), (37, 48), (42, 43), (37, 50), (43, 43), (42, 44), (39, 46), (43, 44), (38, 47), (43, 45), (44, 44), (39, 49), (44, 45), (40, 48), (45, 45), (41, 47), (41, 48), (41, 49), (41, 50), (42, 46), (39, 52), (43, 46), (42, 47), (42, 48), (44, 46), (43, 48), (45, 46), (44, 47), (44, 48), (45, 47)]),
  (50, [(45, 48), (45, 49), (45, 50), (42, 52), (44, 51), (43, 52), (45, 51), (43, 53), (46, 46), (43, 54), (45, 52), (46, 47), (46, 48), (46, 49), (47, 47), (47, 48), (48, 48), (48, 49), (49, 49), (49, 50), (50, 50), (47, 51), (48, 51), (49, 51), (50, 51), (47, 52), (48, 52), (49, 52), (51, 51), (49, 53), (50, 53), (49, 54), (51, 52), (50, 55), (51, 53), (49, 56), (52, 52), (51, 55), (52, 53), (50, 57), (53, 53), (52, 55), (53, 54), (53, 55), (54, 54), (54, 55), (55, 55), (52, 57), (54, 56), (55, 56)]),
  (50, [(53, 58), (54, 57), (56, 56), (55, 58), (50, 61), (56, 57), (56, 58), (54, 59), (57, 57), (57, 58), (58, 58), (56, 59), (52, 61), (53, 60), (57, 59), (58, 59), (55, 60), (55, 61), (53, 62), (56, 60), (59, 59), (55, 62), (57, 60), (58, 60), (58, 61), (56, 63), (55, 64), (57, 62), (59, 60), (59, 61), (53, 66), (50, 68), (57, 64), (59, 62), (59, 63), (57, 65), (60, 60), (60, 61), (61, 61), (57, 66), (58, 66), (60, 62), (61, 62), (61, 63), (55, 68), (59, 66), (62, 62), (62, 63), (63, 63), (60, 65)]),
  (50, [(61, 65), (62, 64), (63, 64), (60, 66), (62, 65), (63, 65), (64, 64), (46, 79), (62, 66), (64, 65), (62, 67), (63, 67), (65, 65), (64, 66), (60, 68), (64, 67), (65, 66), (61, 69), (65, 67), (62, 68), (66, 66), (62, 69), (66, 67), (63, 70), (67, 67), (59, 75), (64, 69), (65, 68), (62, 71), (65, 69), (65, 70), (66, 68), (63, 72), (67, 68), (66, 70), (67, 69), (67, 70), (63, 74), (62, 75), (65, 72), (66, 71), (64, 74), (68, 68), (66, 72), (68, 69), (68, 70), (69, 69), (69, 70), (70, 70), (62, 78)]),
  (50, [(67, 74), (68, 71), (67, 75), (69, 71), (70, 71), (63, 80), (69, 72), (70, 72), (62, 81), (69, 73), (71, 71), (69, 74), (70, 74), (71, 72), (70, 75), (70, 76), (72, 72), (69, 77), (71, 74), (72, 73), (71, 75), (72, 74), (73, 73), (72, 75), (73, 74), (70, 78), (74, 74), (73, 76), (74, 75), (74, 76), (75, 75), (75, 76), (76, 76), (71, 79), (75, 77), (76, 77), (72, 79), (73, 78), (77, 77), (74, 78), (71, 81), (75, 78), (76, 78), (75, 79), (76, 79), (77, 78), (75, 80), (77, 79), (74, 81), (68, 83)]),
  (50, [(77, 80), (76, 81), (78, 78), (73, 82), (78, 79), (74, 82), (79, 79), (78, 80), (76, 82), (79, 80), (70, 84), (78, 81), (80, 80), (79, 81), (73, 83), (68, 87), (80, 81), (70, 86), (78, 82), (76, 83), (81, 81), (63, 94), (77, 83), (80, 82), (74, 84), (70, 88), (75, 84), (81, 82), (74, 85), (78, 83), (77, 84), (79, 83), (74, 87), (75, 86), (82, 82), (76, 87), (70, 91), (78, 84), (81, 83), (79, 84), (73, 89), (78, 85), (80, 84), (79, 85), (78, 86), (82, 83), (81, 84), (79, 87), (77, 89), (80, 86)]),
  (50, [(81, 85), (76, 90), (78, 88), (82, 84), (81, 87), (78, 89), (83, 83), (82, 85), (77, 92), (68, 96), (82, 86), (82, 87), (75, 94), (79, 90), (83, 84), (79, 91), (80, 90), (79, 92), (83, 85), (79, 93), (81, 90), (83, 86), (84, 84), (78, 94), (81, 92), (79, 94), (84, 85), (82, 90), (80, 94), (84, 86), (85, 85), (82, 92), (83, 89), (85, 86), (85, 87), (75, 98), (86, 86), (86, 87), (87, 87), (82, 94), (84, 89), (85, 88), (83, 92), (80, 95), (86, 88), (87, 88), (84, 90), (86, 89), (87, 89), (80, 97)]),
  (50, [(85, 90), (80, 98), (88, 88), (86, 90), (87, 90), (88, 89), (87, 91), (86, 92), (89, 89), (86, 93), (87, 93), (88, 90), (85, 94), (88, 91), (89, 90), (88, 92), (89, 91), (88, 93), (89, 92), (82, 99), (90, 90), (83, 97), (90, 91), (88, 94), (91, 91), (78, 105), (91, 92), (85, 95), (92, 92), (84, 97), (92, 93), (87, 95), (93, 93), (85, 97), (91, 94), (85, 98), (92, 94), (87, 97), (93, 94), (88, 96), (84, 100), (89, 95), (89, 96), (71, 113), (94, 94), (86, 99), (88, 98), (90, 95), (90, 96), (91, 95)]),
  (50, [(91, 96), (92, 95), (92, 96), (93, 95), (93, 96), (91, 97), (89, 99), (92, 97), (89, 100), (94, 95), (94, 96), (93, 98), (90, 99), (88, 102), (91, 99), (94, 97), (92, 99), (94, 98), (93, 99), (88, 104), (93, 100), (76, 117), (91, 101), (87, 106), (95, 95), (95, 96), (96, 96), (69, 123), (93, 102), (85, 109), (95, 97), (96, 97), (95, 98), (96, 98), (94, 102), (80, 116), (97, 97), (85, 110), (97, 98), (95, 99), (98, 98), (95, 100), (96, 100), (92, 106), (92, 107), (97, 99), (94, 105), (98, 99), (96, 101), (98, 100)]),
  (50, [(96, 102), (95, 103), (96, 103), (97, 101), (99, 99), (98, 101), (99, 100), (98, 102), (100, 100), (98, 103), (88, 111), (97, 104), (99, 101), (98, 104), (100, 101), (88, 114), (100, 102), (97, 105), (100, 103), (98, 105), (101, 101), (91, 111), (101, 102), (97, 107), (102, 102), (98, 107), (102, 103), (98, 108), (103, 103), (93, 113), (102, 104), (99, 106), (103, 104), (100, 106), (101, 105), (96, 110), (104, 104), (87, 121), (103, 105), (101, 106), (101, 107), (102, 106), (104, 105), (103, 106), (103, 107), (93, 116), (103, 108), (104, 106), (105, 105), (101, 109)]),
  (50, [(104, 108), (102, 109), (97, 111), (105, 106), (105, 107), (97, 112), (105, 108), (104, 109), (106, 106), (106, 107), (107, 107), (106, 108), (107, 108), (105, 109), (108, 108), (104, 110), (100, 112), (100, 113), (106, 109), (107, 109), (93, 123), (108, 109), (101, 112), (103, 111), (102, 112), (102, 113), (106, 110), (107, 110), (109, 109), (108, 110), (104, 112), (104, 113), (104, 114), (105, 111), (100, 117), (100, 118), (109, 110), (105, 113), (106, 111), (107, 111), (102, 115), (108, 111), (107, 112), (107, 113), (110, 110), (108, 113), (108, 114), (104, 116), (109, 111), (104, 118)]),
  (50, [(102, 119), (109, 112), (109, 113), (109, 114), (105, 117), (105, 118), (110, 111), (106, 115), (107, 115), (110, 112), (110, 113), (110, 114), (108, 117), (108, 118), (105, 120), (93, 132), (103, 122), (109, 115), (111, 111), (109, 117), (109, 118), (111, 112), (111, 113), (111, 114), (112, 112), (112, 113), (113, 113), (113, 114), (114, 114), (109, 120), (105, 124), (106, 122), (109, 121), (106, 123), (108, 122), (110, 119), (108, 123), (111, 115), (111, 116), (111, 117), (112, 115), (113, 115), (114, 115), (114, 116), (114, 117), (114, 118), (109, 125), (111, 119), (104, 128), (111, 120)]),
  (50, [(112, 119), (113, 119), (114, 119), (113, 120), (114, 120), (112, 121), (115, 115), (115, 116), (116, 116), (116, 117), (117, 117), (117, 118), (118, 118), (111, 123), (112, 122), (113, 122), (115, 119), (116, 119), (117, 119), (118, 119), (117, 120), (118, 120), (116, 121), (117, 121), (118, 121), (113, 126), (119, 119), (110, 128), (119, 120), (107, 132), (120, 120), (119, 121), (117, 122), (120, 121), (117, 123), (118, 123), (121, 121), (118, 124), (118, 125), (111, 128), (119, 122), (116, 126), (120, 122), (118, 126), (120, 123), (121, 122), (120, 124), (121, 123), (111, 130), (121, 124)]),
  (50, [(121, 125), (113, 129), (120, 126), (114, 130), (122, 122), (121, 126), (122, 123), (115, 127), (123, 123), (122, 125), (123, 124), (123, 125), (124, 124), (124, 125), (125, 125), (112, 134), (123, 126), (119, 127), (124, 126), (125, 126), (120, 128), (111, 137), (121, 127), (121, 128), (126, 126), (118, 131), (119, 129), (119, 130), (120, 129), (120, 130), (118, 132), (122, 127), (122, 128), (123, 127), (123, 128), (124, 127), (125, 127), (125, 128), (119, 133), (120, 132), (122, 129), (126, 127), (126, 128), (123, 130), (124, 129), (125, 129), (125, 130), (121, 135), (123, 131), (118, 139)]),
  (50, [(126, 129), (126, 130), (122, 133), (123, 132), (123, 133), (124, 132), (126, 131), (125, 133), (127, 127), (127, 128), (128, 128), (126, 132), (126, 133), (120, 142), (123, 136), (126, 134), (126, 135), (127, 129), (128, 129), (128, 130), (122, 139), (123, 138), (126, 136), (127, 131), (128, 131), (125, 139), (129, 129), (129, 130), (130, 130), (128, 132), (128, 133), (126, 140), (129, 131), (130, 131), (128, 135), (126, 142), (121, 148), (129, 132), (131, 131), (130, 133), (128, 136), (129, 134), (130, 134), (131, 132), (131, 133), (126, 145), (127, 138), (131, 134), (132, 132), (132, 133)]),
  (50, [(133, 133), (130, 137), (132, 134), (133, 134), (133, 135), (129, 138), (134, 134), (134, 135), (135, 135), (132, 136), (133, 136), (132, 137), (133, 137), (134, 136), (135, 136), (134, 137), (135, 137), (133, 138), (133, 139), (133, 140), (136, 136), (135, 138), (136, 137), (135, 140), (137, 137), (134, 141), (135, 141), (136, 138), (136, 139), (137, 138), (137, 139), (137, 140), (136, 141), (136, 142), (138, 138), (138, 139), (139, 139), (139, 140), (140, 140), (138, 141), (139, 141), (140, 141), (140, 142), (137, 144), (141, 141), (141, 142), (142, 142), (140, 143), (138, 144), (139, 144)]),
  (50, [(141, 143), (142, 143), (140, 145), (141, 144), (142, 144), (141, 145), (143, 143), (140, 147), (141, 146), (143, 144), (141, 147), (143, 145), (144, 144), (131, 153), (144, 145), (141, 148), (145, 145), (144, 146), (136, 152), (145, 146), (142, 149), (145, 147), (146, 146), (135, 153), (146, 147), (143, 149), (147, 147), (140, 152), (144, 149), (146, 148), (145, 149), (147, 148), (135, 155), (146, 149), (146, 150), (147, 149), (148, 148), (139, 153), (144, 151), (144, 152), (148, 149), (148, 150), (142, 153), (146, 151), (149, 149), (149, 150), (150, 150), (143, 153), (138, 156), (139, 156)]),
  (50, [(148, 151), (148, 152), (145, 153), (141, 156), (149, 151), (150, 151), (150, 152), (147, 153), (137, 162), (144, 155), (146, 154), (145, 155), (148, 153), (144, 157), (151, 151), (151, 152), (152, 152), (150, 153), (146, 157), (147, 156), (147, 157), (149, 154), (150, 154), (143, 161), (148, 156), (149, 155), (151, 153), (152, 153), (149, 156), (150, 156), (150, 157), (151, 154), (152, 154), (147, 161), (147, 162), (151, 155), (152, 155), (148, 160), (153, 153), (152, 156), (152, 157), (150, 159), (150, 160), (153, 154), (150, 162), (151, 158), (152, 158), (153, 155), (154, 154), (147, 165)]),
  (50, [(153, 156), (153, 157), (154, 155), (152, 161), (152, 162), (154, 156), (155, 155), (153, 158), (149, 165), (155, 156), (155, 157), (152, 164), (156, 156), (156, 157), (157, 157), (153, 162), (155, 158), (154, 159), (154, 160), (156, 158), (157, 158), (155, 159), (155, 160), (155, 161), (156, 159), (157, 159), (158, 158), (157, 161), (157, 162), (156, 163), (157, 163), (158, 159), (158, 160), (158, 161), (158, 162), (157, 164), (159, 159), (159, 160), (160, 160), (160, 161), (161, 161), (161, 162), (162, 162), (161, 163), (162, 163), (155, 166), (163, 163), (160, 164), (161, 164), (162, 164)]),
  (50, [(153, 169), (163, 164), (157, 167), (150, 178), (159, 165), (160, 165), (164, 164), (162, 165), (158, 167), (163, 165), (159, 166), (160, 166), (161, 166), (162, 166), (164, 165), (163, 166), (162, 167), (148, 179), (163, 167), (158, 169), (164, 166), (160, 168), (165, 165), (164, 167), (159, 169), (163, 168), (161, 169), (162, 169), (165, 166), (163, 169), (164, 168), (165, 167), (161, 171), (162, 171), (166, 166), (164, 170), (163, 172), (166, 167), (165, 168), (163, 174), (167, 167), (164, 172), (165, 169), (165, 170), (166, 168), (163, 175), (160, 176), (167, 168), (166, 169), (166, 170)]),
  (50, [(164, 175), (167, 169), (167, 170), (163, 178), (168, 168), (166, 172), (157, 179), (167, 171), (168, 169), (168, 170), (167, 173), (167, 174), (169, 169), (169, 170), (170, 170), (168, 172), (165, 178), (168, 173), (169, 171), (170, 171), (170, 172), (169, 173), (170, 173), (170, 174), (171, 171), (171, 172), (172, 172), (171, 173), (172, 173), (172, 174), (173, 173), (173, 174), (174, 174), (169, 176), (171, 175), (172, 175), (170, 177), (173, 175), (174, 175), (171, 176), (172, 176), (171, 177), (173, 176), (174, 176), (175, 175), (174, 177), (174, 178), (167, 180), (167, 181), (175, 176)]),
  (50, [(162, 185), (175, 177), (175, 178), (165, 184), (176, 176), (169, 179), (176, 177), (176, 178), (177, 177), (177, 178), (178, 178), (171, 179), (172, 179), (169, 182), (173, 179), (174, 179), (172, 181), (173, 180), (174, 180), (174, 181), (172, 182), (175, 179), (173, 182), (174, 182), (175, 180), (175, 181), (176, 179), (171, 183), (177, 179), (178, 179), (176, 181), (177, 180), (178, 180), (178, 181), (176, 182), (169, 185), (177, 182), (178, 182), (166, 189), (175, 184), (164, 195), (171, 185), (176, 183), (161, 197), (177, 183), (178, 183), (177, 184), (178, 184), (179, 179), (168, 190)]),
  (50, [(173, 186), (179, 180), (179, 181), (172, 187), (180, 180), (180, 181), (181, 181), (175, 186), (177, 185), (180, 182), (181, 182), (173, 189), (176, 186), (174, 190), (182, 182), (178, 186), (179, 184), (180, 183), (181, 183), (180, 184), (181, 184), (176, 188), (182, 183), (177, 188), (182, 184), (177, 189), (178, 189), (178, 190), (179, 185), (178, 191), (183, 183), (180, 185), (183, 184), (169, 198), (184, 184), (176, 193), (182, 185), (180, 186), (181, 186), (179, 187), (172, 198), (177, 195), (182, 186), (181, 187), (183, 185), (179, 189), (184, 185), (182, 187), (180, 189), (181, 189)]),
  (50, [(183, 186), (182, 188), (184, 186), (182, 189), (182, 190), (183, 187), (182, 191), (184, 187), (185, 185), (183, 188), (180, 193), (184, 188), (183, 190), (184, 189), (185, 186), (183, 192), (184, 191), (184, 192), (175, 202), (185, 187), (186, 186), (182, 196), (179, 197), (185, 188), (183, 194), (186, 187), (185, 190), (183, 195), (185, 191), (186, 188), (187, 187), (186, 189), (186, 190), (178, 204), (187, 188), (186, 192), (187, 189), (187, 190), (188, 188), (187, 191), (188, 189), (188, 190), (189, 189), (189, 190), (190, 190), (189, 191), (190, 191), (190, 192), (191, 191), (191, 192)]),
  (50, [(192, 192), (180, 203), (188, 193), (188, 194), (189, 193), (190, 193), (190, 194), (191, 193), (192, 193), (192, 194), (189, 196), (191, 195), (192, 195), (191, 196), (192, 196), (180, 207), (193, 193), (193, 194), (194, 194), (189, 197), (193, 195), (194, 195), (193, 196), (194, 196), (195, 195), (185, 202), (195, 196), (192, 198), (196, 196), (190, 199), (190, 200), (193, 197), (194, 197), (192, 200), (190, 201), (195, 197), (194, 198), (196, 197), (186, 204), (195, 198), (193, 199), (196, 198), (194, 200), (190, 202), (195, 199), (195, 200), (197, 197), (196, 200), (191, 203), (195, 201)]),
  (50, [(197, 198), (196, 201), (191, 204), (192, 204), (198, 198), (197, 199), (197, 200), (193, 203), (195, 202), (198, 199), (198, 200), (195, 203), (194, 204), (196, 203), (199, 199), (199, 200), (200, 200), (196, 204), (196, 205), (199, 201), (200, 201), (195, 206), (197, 203), (198, 202), (201, 201), (195, 207), (198, 203), (197, 205), (199, 202), (200, 202), (198, 204), (199, 203), (200, 203), (201, 202), (192, 212), (199, 204), (201, 203), (200, 205), (197, 209), (191, 213), (201, 204), (201, 205), (202, 202), (194, 212), (185, 216), (202, 203), (201, 206), (200, 208), (203, 203), (202, 204)]),
  (50, [(202, 205), (201, 208), (203, 204), (203, 205), (196, 213), (202, 206), (204, 204), (204, 205), (205, 205), (202, 207), (202, 208), (202, 209), (204, 206), (205, 206), (203, 209), (193, 215), (204, 207), (205, 207), (206, 206), (205, 209), (190, 217), (204, 210), (206, 207), (206, 208), (206, 209), (189, 218), (207, 207), (207, 208), (208, 208), (208, 209), (209, 209), (207, 210), (208, 210), (209, 210), (198, 215), (195, 217), (210, 210), (208, 211), (209, 211), (203, 213), (203, 214), (210, 211), (198, 216), (206, 212), (205, 213), (205, 214), (211, 211), (207, 212), (208, 212), (209, 212)]),
  (50, [(206, 214), (191, 223), (210, 212), (207, 213), (208, 213), (209, 213), (209, 214), (211, 212), (210, 213), (210, 214), (204, 215), (205, 215), (200, 218), (211, 213), (211, 214), (198, 221), (206, 215), (199, 220), (212, 212), (205, 216), (207, 215), (208, 215), (209, 215), (198, 222), (212, 213), (212, 214), (204, 217), (205, 217), (207, 216), (208, 216), (213, 213), (213, 214), (214, 214), (210, 216), (204, 219), (205, 219), (207, 217), (208, 217), (211, 216), (205, 220), (206, 219), (212, 215), (207, 218), (208, 218), (209, 218), (208, 219), (211, 217), (213, 215), (214, 215), (212, 216)]),
  (50, [(209, 220), (207, 221), (211, 218), (210, 220), (211, 219), (213, 216), (214, 216), (212, 217), (211, 220), (207, 222), (208, 222), (211, 221), (201, 229), (213, 217), (215, 215), (212, 219), (208, 223), (209, 223), (205, 227), (213, 218), (214, 218), (213, 219), (215, 216), (206, 227), (210, 224), (213, 220), (214, 220), (209, 226), (213, 221), (214, 221), (216, 216), (198, 232), (210, 227), (210, 228), (206, 229), (211, 226), (215, 218), (214, 222), (216, 217), (208, 229), (212, 224), (212, 225), (215, 220), (214, 223), (216, 218), (215, 221), (217, 217), (214, 224), (214, 225), (212, 228)]),
  (50, [(216, 220), (202, 233), (217, 218), (216, 221), (217, 219), (214, 227), (214, 228), (208, 230), (218, 218), (215, 223), (218, 219), (217, 221), (219, 219), (215, 224), (218, 220), (213, 229), (219, 220), (218, 221), (210, 231), (219, 221), (220, 220), (216, 224), (216, 225), (220, 221), (210, 234), (218, 222), (221, 221), (219, 222), (211, 233), (217, 224), (217, 225), (220, 222), (215, 229), (219, 223), (221, 222), (218, 224), (218, 225), (220, 223), (219, 225), (212, 233), (221, 223), (220, 224), (222, 222), (219, 226), (221, 224), (221, 225), (219, 228), (220, 226), (222, 223), (220, 227)]),
  (50, [(221, 226), (210, 240), (222, 224), (222, 225), (223, 223), (213, 237), (219, 229), (215, 231), (223, 224), (223, 225), (222, 227), (222, 228), (224, 224), (224, 225), (225, 225), (216, 231), (223, 227), (223, 228), (224, 226), (225, 226), (224, 227), (225, 227), (225, 228), (217, 231), (226, 226), (214, 241), (226, 227), (226, 228), (227, 227), (227, 228), (228, 228), (224, 229), (225, 229), (218, 232), (218, 233), (220, 231), (219, 233), (226, 229), (221, 231), (227, 229), (228, 229), (220, 234), (221, 232), (221, 233), (221, 234), (223, 230), (222, 231), (221, 235), (220, 236), (224, 230)]),
  (50, [(229, 229), (222, 233), (223, 231), (221, 237), (208, 250), (226, 230), (224, 231), (227, 230), (228, 230), (222, 236), (224, 232), (225, 232), (226, 231), (225, 234), (227, 231), (228, 231), (226, 232), (226, 233), (229, 230), (228, 232), (228, 233), (228, 234), (225, 237), (227, 235), (228, 235), (229, 231), (224, 238), (227, 236), (228, 236), (229, 232), (229, 233), (229, 234), (226, 238), (222, 242), (229, 235), (228, 238), (230, 230), (220, 244), (229, 236), (228, 239), (229, 237), (225, 241), (215, 249), (230, 231), (225, 242), (229, 238), (226, 241), (230, 232), (230, 233), (230, 234)]),
  (50, [(231, 231), (227, 242), (230, 235), (208, 259), (231, 232), (231, 233), (231, 234), (227, 243), (232, 232), (232, 233), (233, 233), (233, 234), (234, 234), (232, 235), (233, 235), (234, 235), (227, 244), (232, 236), (235, 235), (234, 236), (233, 237), (234, 237), (235, 236), (221, 249), (235, 237), (233, 238), (236, 236), (230, 241), (236, 237), (235, 238), (237, 237), (229, 245), (224, 248), (236, 238), (231, 241), (237, 238), (230, 243), (236, 239), (233, 240), (237, 239), (238, 238), (232, 242), (235, 240), (235, 241), (238, 239), (230, 244), (236, 240), (236, 241), (239, 239), (237, 241)]),
  (50, [(236, 242), (229, 248), (237, 242), (238, 240), (238, 241), (228, 250), (236, 243), (239, 240), (239, 241), (223, 252), (232, 245), (239, 242), (234, 245), (238, 243), (232, 246), (236, 244), (240, 240), (240, 241), (241, 241), (236, 245), (240, 242), (241, 242), (238, 244), (236, 246), (242, 242), (237, 246), (240, 243), (241, 243), (233, 247), (234, 247), (242, 243), (233, 248), (235, 247), (230, 250), (239, 246), (240, 244), (243, 243), (224, 257), (237, 247), (242, 244), (241, 245), (237, 248), (229, 254), (242, 245), (241, 246), (243, 244), (238, 248), (242, 246), (236, 249), (243, 245)]),
  (50, [(239, 248), (226, 259), (230, 253), (243, 246), (244, 244), (238, 249), (240, 247), (241, 247), (244, 245), (240, 248), (242, 247), (232, 252), (245, 245), (242, 248), (239, 250), (234, 253), (245, 246), (236, 251), (240, 249), (243, 248), (246, 246), (232, 254), (242, 249), (240, 250), (241, 250), (244, 247), (235, 254), (242, 250), (244, 248), (245, 247), (236, 254), (239, 252), (245, 248), (246, 247), (233, 256), (234, 256), (246, 248), (244, 249), (241, 251), (234, 258), (240, 252), (245, 249), (244, 250), (241, 253), (242, 252), (246, 249), (247, 247), (243, 251), (237, 258), (247, 248)]),
  (50, [(246, 250), (241, 254), (248, 248), (239, 256), (242, 254), (242, 255), (244, 251), (239, 258), (247, 249), (244, 252), (245, 251), (248, 249), (240, 256), (247, 250), (246, 251), (245, 253), (248, 250), (246, 252), (242, 257), (246, 253), (249, 249), (238, 262), (243, 256), (245, 254), (245, 255), (249, 250), (243, 258), (247, 251), (246, 255), (233, 265), (250, 250), (244, 256), (247, 253), (248, 252), (241, 261), (248, 253), (240, 263), (245, 257), (242, 262), (249, 251), (247, 254), (247, 255), (249, 252), (248, 254), (250, 251), (245, 259), (244, 260), (250, 252), (239, 265), (250, 253)]),
  (50, [(245, 260), (238, 266), (249, 254), (249, 255), (247, 257), (248, 256), (247, 258), (250, 254), (251, 251), (248, 258), (246, 261), (251, 252), (247, 259), (251, 253), (252, 252), (248, 259), (252, 253), (247, 260), (253, 253), (250, 256), (248, 260), (251, 254), (251, 255), (250, 258), (252, 254), (252, 255), (253, 254), (253, 255), (243, 268), (250, 259), (245, 265), (240, 272), (241, 272), (251, 256), (254, 254), (254, 255), (255, 255), (251, 258), (253, 256), (248, 264), (253, 257), (250, 262), (253, 258), (251, 259), (244, 271), (246, 268), (254, 256), (255, 256), (254, 257), (255, 257)]),
  (50, [(254, 258), (255, 258), (246, 271), (253, 260), (251, 261), (251, 262), (254, 259), (255, 259), (256, 256), (253, 261), (256, 257), (254, 260), (257, 257), (248, 269), (257, 258), (247, 271), (258, 258), (254, 261), (256, 259), (255, 262), (257, 259), (255, 263), (258, 259), (256, 260), (248, 272), (257, 260), (249, 270), (258, 260), (259, 259), (256, 261), (256, 262), (257, 261), (257, 262), (259, 260), (258, 262), (251, 266), (258, 263), (251, 267), (260, 260), (259, 261), (259, 262), (254, 265), (259, 263), (249, 277), (260, 261), (260, 262), (258, 264), (260, 263), (254, 266), (255, 266)]),
  (50, [(261, 261), (261, 262), (262, 262), (261, 263), (262, 263), (257, 265), (263, 263), (260, 264), (254, 270), (255, 270), (256, 266), (253, 274), (257, 266), (261, 264), (262, 264), (254, 272), (263, 264), (253, 277), (260, 265), (255, 273), (259, 266), (256, 271), (259, 267), (257, 271), (261, 265), (262, 265), (264, 264), (263, 265), (246, 286), (260, 268), (259, 270), (261, 266), (262, 266), (261, 267), (263, 266), (261, 268), (263, 267), (264, 265), (263, 268), (258, 276), (263, 269), (261, 270), (262, 270), (262, 271), (264, 266), (263, 271), (264, 267), (259, 277), (265, 265), (262, 272)]),
  (50, [(264, 269), (263, 272), (262, 273), (262, 274), (264, 270), (265, 266), (262, 275), (265, 267), (263, 275), (265, 268), (246, 290), (265, 269), (266, 266), (258, 279), (266, 267), (265, 270), (267, 267), (259, 278), (267, 268), (264, 276), (268, 268), (264, 277), (268, 269), (266, 271), (269, 269), (267, 271), (268, 270), (268, 271), (269, 270), (269, 271), (265, 276), (267, 272), (270, 270), (270, 271), (271, 271), (269, 272), (268, 273), (268, 274), (269, 273), (270, 272), (271, 272), (268, 276), (270, 273), (271, 273), (271, 274), (269, 277), (272, 272), (271, 275), (271, 276), (272, 273)]),
  (50, [(272, 274), (259, 285), (273, 273), (273, 274), (274, 274), (252, 289), (273, 275), (274, 275), (274, 276), (273, 277), (275, 275), (275, 276), (276, 276), (275, 277), (276, 277), (269, 278), (277, 277), (269, 279), (266, 281), (270, 278), (271, 278), (270, 279), (271, 279), (250, 299), (269, 281), (270, 280), (272, 278), (260, 288), (272, 279), (273, 278), (274, 278), (273, 279), (274, 279), (275, 278), (276, 278), (275, 279), (277, 278), (259, 289), (277, 279), (275, 280), (276, 280), (267, 283), (277, 280), (276, 281), (268, 284), (277, 281), (275, 282), (276, 282), (261, 289), (277, 282)]),
  (50, [(271, 283), (271, 284), (262, 291), (270, 285), (271, 285), (269, 286), (278, 278), (272, 284), (278, 279), (273, 283), (279, 279), (274, 284), (278, 280), (275, 283), (279, 280), (278, 281), (277, 283), (279, 281), (280, 280), (278, 282), (277, 285), (280, 281), (265, 289), (275, 286), (281, 281), (280, 282), (277, 286), (265, 292), (281, 282), (266, 289), (272, 287), (272, 288), (282, 282), (273, 287), (274, 287), (274, 288), (278, 283), (278, 284), (279, 283), (279, 284), (278, 285), (277, 288), (280, 283), (280, 284), (270, 292), (281, 283), (281, 284), (268, 294), (279, 286), (282, 283)]),
  (50, [(282, 284), (273, 290), (280, 286), (282, 285), (276, 289), (281, 286), (277, 289), (276, 291), (277, 290), (282, 286), (278, 287), (278, 288), (279, 287), (279, 288), (276, 293), (274, 295), (283, 283), (283, 284), (284, 284), (281, 287), (283, 285), (284, 285), (271, 298), (282, 287), (285, 285), (271, 299), (283, 286), (284, 286), (279, 289), (278, 291), (285, 286), (279, 291), (280, 289), (279, 292), (280, 290), (281, 289), (286, 286), (281, 290), (281, 291), (282, 289), (283, 287), (284, 287), (284, 288), (279, 295), (285, 287), (285, 288), (280, 294), (280, 295), (279, 297), (282, 293)]),
  (50, [(286, 287), (286, 288), (281, 296), (282, 294), (282, 295), (281, 297), (283, 289), (284, 289), (283, 290), (284, 290), (285, 289), (283, 292), (285, 290), (285, 291), (287, 287), (287, 288), (288, 288), (284, 293), (286, 290), (286, 291), (285, 293), (286, 292), (284, 295), (283, 296), (285, 294), (285, 295), (286, 293), (285, 296), (282, 301), (276, 304), (287, 289), (288, 289), (287, 290), (288, 290), (288, 291), (287, 292), (288, 292), (279, 302), (283, 298), (284, 298), (287, 293), (288, 293), (285, 298), (284, 300), (287, 294), (288, 294), (289, 289), (287, 296), (289, 290), (289, 291)]),
  (50, [(290, 290), (290, 291), (291, 291), (290, 292), (291, 292), (286, 301), (292, 292), (280, 304), (290, 293), (291, 293), (289, 294), (292, 293), (290, 294), (291, 294), (291, 295), (292, 294), (293, 293), (288, 300), (292, 296), (291, 297), (293, 294), (293, 295), (281, 305), (293, 296), (294, 294), (294, 295), (295, 295), (294, 296), (295, 296), (279, 308), (296, 296), (295, 297), (289, 300), (296, 297), (291, 299), (291, 300), (297, 297), (292, 300), (293, 298), (287, 302), (292, 301), (293, 299), (294, 298), (295, 298), (284, 305), (296, 298), (295, 299), (295, 300), (297, 298), (296, 300)]),
  (50, [(295, 301), (297, 299), (297, 300), (286, 305), (287, 303), (297, 301), (288, 304), (290, 302), (291, 302), (270, 315), (298, 298), (285, 308), (284, 309), (298, 299), (298, 300), (293, 302), (299, 299), (299, 300), (300, 300), (294, 302), (299, 301), (300, 301), (296, 302), (291, 303), (301, 301), (297, 302), (292, 304), (285, 312), (287, 306), (288, 306), (293, 303), (293, 304), (288, 308), (289, 305), (294, 303), (295, 303), (295, 304), (298, 302), (296, 304), (276, 317), (299, 302), (300, 302), (286, 313), (293, 305), (301, 302), (274, 319), (290, 306), (294, 305), (295, 305), (292, 306)]),
  (50, [(296, 305), (292, 307), (298, 303), (298, 304), (293, 306), (299, 303), (300, 303), (300, 304), (294, 306), (301, 303), (301, 304), (296, 306), (295, 308), (296, 307), (302, 302), (298, 305), (297, 307), (297, 308), (299, 305), (300, 305), (296, 311), (297, 309), (301, 305), (297, 311), (290, 313), (291, 313), (298, 306), (294, 312), (298, 307), (302, 303), (302, 304), (299, 307), (300, 307), (301, 306), (298, 310), (301, 307), (301, 308), (300, 309), (300, 310), (300, 311), (301, 309), (301, 310), (302, 305), (293, 314), (303, 303), (303, 304), (304, 304), (294, 314), (299, 312), (300, 312)]),
  (50, [(296, 314), (288, 315), (301, 312), (302, 306), (298, 313), (302, 307), (302, 308), (303, 305), (304, 305), (281, 326), (302, 309), (302, 310), (302, 311), (286, 320), (286, 321), (298, 314), (289, 315), (288, 318), (303, 306), (304, 306), (305, 305), (304, 307), (304, 308), (284, 323), (279, 333), (303, 309), (304, 309), (304, 310), (304, 311), (291, 316), (294, 315), (305, 306), (289, 318), (305, 307), (305, 308), (291, 318), (297, 315), (303, 312), (305, 309), (305, 310), (305, 311), (295, 316), (306, 306), (296, 316), (306, 307), (306, 308), (307, 307), (307, 308), (308, 308), (306, 309)]),
  (50, [(306, 310), (307, 309), (308, 309), (308, 310), (308, 311), (301, 315), (309, 309), (309, 310), (310, 310), (310, 311), (311, 311), (306, 312), (300, 316), (307, 312), (308, 312), (301, 316), (299, 317), (300, 317), (309, 312), (310, 312), (311, 312), (301, 318), (307, 313), (308, 313), (291, 327), (302, 315), (299, 319), (309, 313), (310, 313), (311, 313), (312, 312), (306, 314), (301, 320), (307, 314), (308, 314), (302, 316), (300, 322), (297, 325), (309, 314), (312, 313), (311, 314), (304, 315), (295, 328), (294, 329), (298, 323), (291, 333), (296, 329), (299, 323), (313, 313), (298, 325)]),
  (50, [(312, 314), (304, 316), (302, 320), (305, 315), (301, 324), (303, 317), (304, 317), (304, 318), (296, 332), (313, 314), (301, 327), (298, 329), (299, 328), (305, 316), (306, 315), (303, 319), (307, 315), (308, 315), (305, 317), (305, 318), (314, 314), (309, 315), (310, 315), (311, 315), (306, 316), (304, 322), (307, 316), (308, 316), (305, 319), (306, 317), (306, 318), (309, 316), (310, 316), (312, 315), (288, 341), (290, 335), (309, 317), (310, 317), (311, 317), (311, 318), (304, 324), (307, 319), (313, 315), (312, 316), (308, 320), (308, 321), (309, 319), (310, 319), (312, 317), (312, 318)]),
  (50, [(311, 320), (311, 321), (313, 316), (314, 315), (305, 325), (309, 322), (310, 322), (313, 317), (313, 318), (293, 341), (312, 320), (312, 321), (307, 323), (314, 316), (305, 328), (307, 324), (308, 324), (313, 319), (314, 317), (314, 318), (313, 321), (310, 324), (311, 324), (310, 325), (311, 325), (309, 326), (313, 322), (311, 326), (314, 319), (312, 323), (314, 320), (314, 321), (312, 324), (310, 328), (312, 325), (310, 329), (315, 315), (314, 322), (313, 323), (307, 331), (308, 331), (313, 324), (310, 330), (313, 325), (312, 328), (310, 331), (315, 316), (313, 327), (311, 332), (314, 323)]),
  (50, [(284, 351), (315, 317), (315, 318), (313, 328), (314, 325), (313, 329), (316, 316), (314, 326), (314, 327), (312, 333), (296, 348), (316, 317), (316, 318), (315, 320), (315, 321), (313, 331), (317, 317), (317, 318), (318, 318), (302, 345), (315, 322), (316, 319), (303, 340), (316, 320), (316, 321), (304, 342), (317, 319), (318, 319), (317, 320), (318, 320), (318, 321), (306, 335), (315, 323), (307, 335), (308, 335), (317, 322), (319, 319), (315, 325), (319, 320), (319, 321), (320, 320), (320, 321), (321, 321), (314, 334), (311, 336), (319, 322), (310, 337), (320, 322), (321, 322), (315, 329)]),
  (50, [(317, 324), (318, 324), (317, 325), (318, 325), (322, 322), (317, 326), (318, 326), (319, 323), (310, 343), (320, 323), (321, 323), (315, 332), (320, 324), (321, 324), (320, 325), (321, 325), (322, 323), (320, 326), (321, 326), (322, 324), (314, 335), (322, 325), (319, 328), (310, 346), (322, 326), (322, 327), (320, 329), (321, 329), (323, 323), (293, 352), (314, 338), (323, 324), (309, 347), (323, 325), (324, 324), (314, 340), (324, 325), (323, 327), (325, 325), (324, 326), (324, 327), (325, 326), (325, 327), (323, 328), (326, 326), (326, 327), (327, 327), (314, 345), (325, 328), (310, 348)]),
  (50, [(325, 329), (326, 328), (327, 328), (326, 329), (327, 329), (324, 330), (300, 353), (325, 330), (328, 328), (301, 353), (328, 329), (327, 330), (329, 329), (326, 331), (327, 331), (326, 332), (327, 332), (328, 330), (317, 335), (329, 330), (328, 331), (307, 350), (329, 331), (328, 333), (329, 332), (329, 333), (330, 330), (325, 334), (319, 335), (330, 331), (326, 334), (330, 332), (331, 331), (317, 340), (331, 332), (331, 333), (332, 332), (332, 333), (333, 333), (329, 334), (320, 338), (322, 336), (298, 356), (320, 339), (322, 337), (320, 340), (330, 334), (322, 338), (321, 342), (331, 334)]),
  (50, [(322, 339), (332, 334), (333, 334), (323, 336), (325, 335), (319, 345), (324, 336), (326, 335), (327, 335), (324, 337), (297, 357), (326, 336), (327, 336), (318, 347), (328, 335), (327, 337), (334, 334), (326, 338), (328, 336), (325, 340), (329, 336), (328, 337), (326, 340), (330, 335), (328, 338), (327, 342), (331, 335), (330, 336), (332, 335), (333, 335), (331, 336), (329, 340), (332, 336), (333, 336), (326, 345), (332, 337), (333, 337), (312, 353), (332, 338), (333, 338), (330, 342), (332, 339), (333, 339), (334, 335), (333, 340), (333, 341), (333, 342), (334, 336), (333, 343), (309, 355)]),
  (47, [(334, 337), (333, 344), (327, 347), (334, 338), (302, 358), (332, 345), (334, 339), (330, 346), (334, 340), (334, 341), (334, 342), (314, 354), (334, 343), (333, 346), (325, 348), (334, 344), (319, 350), (330, 347), (327, 348), (321, 350), (335, 335), (327, 349), (332, 347), (333, 347), (335, 336), (322, 350), (329, 348), (335, 337), (336, 336), (329, 349), (335, 338), (336, 337), (305, 358), (335, 339), (337, 337), (335, 340), (335, 341), (337, 338), (332, 348), (336, 340), (338, 338), (336, 342), (337, 340), (338, 339), (337, 342), (338, 340), (339, 339)])
]

private lemma witnessBlocks_sum : (witnessBlocks.map (fun b => b.1)).sum = 2997 := rfl

set_option maxRecDepth 4000 in
private lemma witnessBlocks_ok : checkBlocks 4 witnessBlocks = true := rfl

private lemma P_finite (n : ℕ) : ({t : ℕ × ℕ | OMA.S_oeis_a235613.P n t.1 t.2}).Finite := by
  apply ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).finite_toSet.subset
  intro ⟨k, m⟩ hp
  have := hp.2.2.1
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)

theorem solve : OMA.R_oeis_a235613_R1.H1 := by
  intro n hn1 hn2
  obtain ⟨k, m, hk, hkm, hsum, hTk, hTm⟩ :=
    checkBlocks_sound witnessBlocks 4 2997 witnessBlocks_sum witnessBlocks_ok n (by omega) (by omega)
  exact (Set.ncard_pos (P_finite n)).mpr ⟨(k, m), hk, hkm, hsum, hTk, hTm⟩

end A235613H1

theorem OMA.solution : OMA.R_oeis_a235613_R1.H1 := A235613H1.solve
