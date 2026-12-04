import OMAReductions.R_oeis_a244290_R1

-- Step oeis-a244290.R1.H1: hypothesis H1 of reduction oeis-a244290.R1
-- Credit: @walterreade

namespace A244290H1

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
    · cases hmod : Nat.beq (Nat.mod n a) 0 <;> rw [hmod] at h
      · rcases List.mem_cons.mp hd with rfl | hmem
        · intro hdvd
          have hm0 : Nat.mod n d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [hm0] at hmod
          exact Bool.noConfusion hmod
        · exact noDivList_sound ds n (List.pairwise_cons.mp hpw).2 h d hmem hsq
      · exact Bool.noConfusion h
    · have hgt : n + 1 ≤ a * a := by
        have := Nat.le_of_ble_eq_true hle
        simpa only [Nat.add_eq, Nat.mul_eq] using this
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
  · exact Bool.noConfusion h
  · cases h2 : Nat.ble (Nat.add n 1) 27889 <;> rw [h2] at h
    · exact Bool.noConfusion h
    · cases h3 : Nat.beq (Nat.mod n 2) 1 <;> rw [h3] at h
      · exact Bool.noConfusion h
      · have hn3 : 3 ≤ n := Nat.le_of_ble_eq_true h1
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
    · exact Bool.noConfusion h
    · cases hmod : Nat.beq (Nat.mod n d) 0 <;> rw [hmod] at h
      · exact hasDivList_sound ds n (fun x hx => hge x (List.mem_cons_of_mem d hx)) h
      · have hdlt : d < n := by
          have := Nat.le_of_ble_eq_true hlt; simp only [Nat.add_eq] at this; omega
        have hd2 : 2 ≤ d := hge d List.mem_cons_self
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
        exact Nat.not_prime_of_dvd_of_lt hdvd (by omega) hdlt

-- Reusable Lucas primality certificate verifier (arbitrary prime size)
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, _, acc =>
    match Nat.beq e 0 with
    | true => some acc
    | false => none
  | fuel + 1, b, e, m, acc =>
    match Nat.beq e 0 with
    | true => some acc
    | false =>
      let acc' :=
        match Nat.beq (Nat.mod e 2) 1 with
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
    · dsimp only at h
      injection h with hr; subst hr
      have he0 : e = 0 := Nat.eq_of_beq_eq_true he
      subst he0; simp
  | fuel + 1, b, e, m, acc, r, h => by
    dsimp only [powModAux] at h
    cases he : Nat.beq e 0 <;> rw [he] at h
    · dsimp only at h
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      cases hbit : Nat.beq (Nat.mod e 2) 1 <;> rw [hbit] at h
      · dsimp only at h
        have hm0 : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h1 => by
            have : Nat.mod e 2 = 1 := h1
            rw [this] at hbit; exact Bool.noConfusion hbit
          omega
        have ih := powModAux_sound fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m acc r h
        rw [ih]
        have hcast : ((Nat.mod (Nat.mul b b) m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
          change (((b * b) % m : ℕ) : ZMod m) = _
          rw [ZMod.natCast_mod, Nat.cast_mul]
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
          change (((b * b) % m : ℕ) : ZMod m) = _
          rw [ZMod.natCast_mod, Nat.cast_mul]
        have hcast2 : ((Nat.mod (Nat.mul acc b) m : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) := by
          change (((acc * b) % m : ℕ) : ZMod m) = _
          rw [ZMod.natCast_mod, Nat.cast_mul]
        rw [hcast1, hcast2]
        have hexp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hexp, pow_add, pow_mul, sq, pow_one]
        change (acc : ZMod m) * (b : ZMod m) * ((b : ZMod m) * (b : ZMod m)) ^ (e / 2) = _
        ring
    · dsimp only at h
      injection h with hr; subst hr
      have he0 : e = 0 := Nat.eq_of_beq_eq_true he
      subst he0; simp

private def powNat (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => Nat.mul b (powNat b e)

private lemma powNat_eq (b : ℕ) : ∀ e, powNat b e = b ^ e
  | 0 => rfl
  | e + 1 => by
    dsimp only [powNat]
    rw [powNat_eq b e, pow_succ']
    rfl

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
      match powModAux 25 a' pm1 p 1 with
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
          match powModAux 25 a' (Nat.div pm1 r) p 1 with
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
  | .two, p, h => by
    dsimp only [checkCert] at h
    rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  | .small, p, h => isPrimeOdd_sound h
  | .lucas a fs, p, h => by
    dsimp only [checkCert] at h
    cases hp3 : Nat.ble 3 p <;> rw [hp3] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      have hp1 : 1 < p := by have := Nat.le_of_ble_eq_true hp3; omega
      cases hpow : powModAux 25 (Nat.mod a p) (Nat.sub p 1) p 1 with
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
              have hps := powModAux_sound 25 (Nat.mod a p) (Nat.sub p 1) p 1 1 hpow
              have hcast : ((Nat.mod a p : ℕ) : ZMod p) = (a : ZMod p) := by
                change ((a % p : ℕ) : ZMod p) = _; exact ZMod.natCast_mod a p
              rw [hcast, Nat.cast_one, one_mul] at hps
              exact hps.symm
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
                    cases hpv : powModAux 25 (Nat.mod a p) (Nat.div (Nat.sub p 1) r) p 1 with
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
                              have hps := powModAux_sound 25 (Nat.mod a p) (Nat.div (Nat.sub p 1) q) p 1 w hpv
                              have hcast : ((Nat.mod a p : ℕ) : ZMod p) = (a : ZMod p) := by
                                change ((a % p : ℕ) : ZMod p) = _; exact ZMod.natCast_mod a p
                              rw [hcast, Nat.cast_one, one_mul] at hps
                              change (w : ZMod p) = (a : ZMod p) ^ ((p - 1) / q) at hps
                              rw [← hps]
                              have hlt : w < p := by
                                have := Nat.le_of_ble_eq_true hwlt
                                simp only [Nat.add_eq] at this; omega
                              have hne : w ≠ 1 := by
                                intro heq; subst heq; exact Bool.noConfusion hw1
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

-- Predicate for A002313
private abbrev Q (p : ℕ) : Prop := p.Prime ∧ (p = 2 ∨ p % 4 = 1)

private def allCompMod4 (m : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
    match hasDivList m oddPrimes167 with
    | true => allCompMod4 (Nat.add m 4) t
    | false => false

private lemma allCompMod4_sound :
    ∀ (t m : ℕ), 5 ≤ m → m % 4 = 1 → allCompMod4 m t = true →
      ∀ x, m ≤ x → x < m + 4 * t → ¬ Q x
  | 0, _, _, _, _, _, h1, h2 => by omega
  | t + 1, m, hm5, hmod4, h, x, h1, h2 => by
    dsimp only [allCompMod4] at h
    cases hd : hasDivList m oddPrimes167 <;> rw [hd] at h
    · exact Bool.noConfusion h
    · intro ⟨hxp, hx4⟩
      by_cases hxm : x = m
      · rw [hxm] at hxp
        exact hasDivList_sound oddPrimes167 m oddPrimes167_ge2 hd hxp
      · have hxge : m + 4 ≤ x := by omega
        exact allCompMod4_sound t (m + 4) (by omega) (by omega) h x hxge (by omega) ⟨hxp, hx4⟩

private lemma count_Q_step {p q idx : ℕ} (hp : Q p) (hp5 : 5 ≤ p) (hp4 : p % 4 = 1)
    (hcnt : Nat.count Q p = idx) (hlt : p < q)
    (hno : ∀ x, p + 4 ≤ x → x < q → ¬ Q x) :
    Nat.count Q q = idx + 1 := by
  classical
  rw [Nat.count_eq_card_filter_range] at hcnt ⊢
  have hset : (Finset.range q).filter Q = insert p ((Finset.range p).filter Q) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hxq, hxQ⟩
      rcases lt_trichotomy x p with hxlt | rfl | hxgt
      · exact Or.inr ⟨hxlt, hxQ⟩
      · exact Or.inl rfl
      · exfalso
        have hx4 : x % 4 = 1 := hxQ.2.elim (fun h2 => by omega) id
        exact hno x (by omega) hxq hxQ
    · rintro (rfl | ⟨hxlt, hxQ⟩)
      · exact ⟨hlt, hp⟩
      · exact ⟨hxlt.trans hlt, hxQ⟩
  rw [hset, Finset.card_insert_of_notMem]
  · change ((Finset.range p).filter Q).card = idx at hcnt
    omega
  · simp [Finset.mem_filter, Finset.mem_range]

private def checkWit (p c d : ℕ) (sx : Bool) (ax ay : ℕ) (cert : PrimCert) : Bool :=
  match Nat.beq (Nat.add (Nat.mul c c) (Nat.mul d d)) p with
  | false => false
  | true =>
    let q := Nat.add (Nat.mul ax ax) (Nat.mul ay ay)
    match Nat.ble (Nat.add q 1) (Nat.mul p p) with
    | false => false
    | true =>
      let linOk : Bool :=
        match sx with
        | true => Nat.beq (Nat.mul c ax) (Nat.add (Nat.mul d ay) 1)
        | false => Nat.beq (Nat.mul d ay) (Nat.add (Nat.mul c ax) 1)
      match linOk with
      | false => false
      | true => checkCert q cert

private lemma checkWit_sound {p c d : ℕ} {sx : Bool} {ax ay : ℕ} {cert : PrimCert}
    (h : checkWit p c d sx ax ay cert = true) :
    ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ ∃ c' d' x' y' : ℤ,
      (q : ℤ) = x' ^ 2 + y' ^ 2 ∧ c' ^ 2 + d' ^ 2 = (p : ℤ) ∧ c' * x' + d' * y' = 1 := by
  dsimp only [checkWit] at h
  cases hcd : Nat.beq (Nat.add (Nat.mul c c) (Nat.mul d d)) p <;> rw [hcd] at h
  · dsimp only at h; exact Bool.noConfusion h
  · dsimp only at h
    set q := Nat.add (Nat.mul ax ax) (Nat.mul ay ay)
    cases hlt : Nat.ble (Nat.add q 1) (Nat.mul p p) <;> rw [hlt] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      have hcd_eq : c * c + d * d = p := Nat.eq_of_beq_eq_true hcd
      have hq_eq : q = ax * ax + ay * ay := rfl
      have hq_lt : q < p ^ 2 := by
        have := Nat.le_of_ble_eq_true hlt
        simp only [Nat.add_eq, Nat.mul_eq] at this
        rw [sq]; omega
      cases sx with
      | true =>
        dsimp only at h
        cases hlin : Nat.beq (Nat.mul c ax) (Nat.add (Nat.mul d ay) 1) <;> rw [hlin] at h
        · dsimp only at h; exact Bool.noConfusion h
        · dsimp only at h
          have hlin_eq : c * ax = d * ay + 1 := Nat.eq_of_beq_eq_true hlin
          refine ⟨q, checkCert_sound cert q h, hq_lt, (c : ℤ), (d : ℤ), (ax : ℤ), -(ay : ℤ), ?_, ?_, ?_⟩
          · push_cast [hq_eq]; ring
          · have : ((c * c + d * d : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast hcd_eq
            push_cast at this; linarith
          · have : ((c * ax : ℕ) : ℤ) = ((d * ay + 1 : ℕ) : ℤ) := by exact_mod_cast hlin_eq
            push_cast at this; linarith
      | false =>
        dsimp only at h
        cases hlin : Nat.beq (Nat.mul d ay) (Nat.add (Nat.mul c ax) 1) <;> rw [hlin] at h
        · dsimp only at h; exact Bool.noConfusion h
        · dsimp only at h
          have hlin_eq : d * ay = c * ax + 1 := Nat.eq_of_beq_eq_true hlin
          refine ⟨q, checkCert_sound cert q h, hq_lt, (c : ℤ), (d : ℤ), -(ax : ℤ), (ay : ℤ), ?_, ?_, ?_⟩
          · push_cast [hq_eq]; ring
          · have : ((c * c + d * d : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast hcd_eq
            push_cast at this; linarith
          · have : ((d * ay : ℕ) : ℤ) = ((c * ax + 1 : ℕ) : ℤ) := by exact_mod_cast hlin_eq
            push_cast at this; linarith

private abbrev Step := ℕ × ℕ × ℕ × Bool × ℕ × ℕ × PrimCert

private def checkSteps (n p endP : ℕ) : List Step → Bool
  | [] => Nat.beq p endP
  | (h, c, d, sx, ax, ay, cert) :: rest =>
    match checkWit p c d sx ax ay cert with
    | false => false
    | true =>
      match Nat.ble 1 h with
      | false => false
      | true =>
        let q := Nat.add p (Nat.mul 4 h)
        match isPrimeOdd q with
        | false => false
        | true =>
          match allCompMod4 (Nat.add p 4) (Nat.sub h 1) with
          | false => false
          | true => checkSteps (Nat.add n 1) q endP rest

private lemma checkSteps_sound :
    ∀ (L : List Step) (n p endP : ℕ),
      2 ≤ n → 5 ≤ p → p % 4 = 1 → p.Prime → Nat.count Q p = n - 1 →
      checkSteps n p endP L = true →
      endP.Prime ∧ 5 ≤ endP ∧ endP % 4 = 1 ∧ Nat.count Q endP = n + L.length - 1 ∧
      ∀ j, n ≤ j → j < n + L.length →
        ∃ q : ℕ, q.Prime ∧ q < OMA.S_oeis_a244290.P j ^ 2 ∧ ∃ c d x y : ℤ,
          (q : ℤ) = x ^ 2 + y ^ 2 ∧ c ^ 2 + d ^ 2 = (OMA.S_oeis_a244290.P j : ℤ) ∧ c * x + d * y = 1
  | [], n, p, endP, _, hp5, hp4, hpp, hcnt, h => by
    dsimp only [checkSteps] at h
    have heq : p = endP := Nat.eq_of_beq_eq_true h
    subst heq
    exact ⟨hpp, hp5, hp4, by simpa using hcnt, fun _ h1 h2 => by simp at h2; omega⟩
  | (hg, c, d, sx, ax, ay, cert) :: rest, n, p, endP, hn, hp5, hp4, hpp, hcnt, h => by
    dsimp only [checkSteps] at h
    cases hw : checkWit p c d sx ax ay cert <;> rw [hw] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hhg : Nat.ble 1 hg <;> rw [hhg] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        set q := Nat.add p (Nat.mul 4 hg)
        cases hq : isPrimeOdd q <;> rw [hq] at h
        · dsimp only at h; exact Bool.noConfusion h
        · dsimp only at h
          cases hcomp : allCompMod4 (Nat.add p 4) (Nat.sub hg 1) <;> rw [hcomp] at h
          · dsimp only at h; exact Bool.noConfusion h
          · dsimp only at h
            have hhg1 : 1 ≤ hg := Nat.le_of_ble_eq_true hhg
            have hqeq : q = p + 4 * hg := by simp only [q, Nat.add_eq, Nat.mul_eq]
            have hqp : q.Prime := isPrimeOdd_sound hq
            have hno : ∀ x, p + 4 ≤ x → x < q → ¬ Q x := by
              intro x hx1 hx2
              exact allCompMod4_sound (hg - 1) (p + 4) (by omega) (by omega)
                (by simpa only [Nat.add_eq, Nat.sub_eq] using hcomp) x hx1 (by omega)
            have hpQ : Q p := ⟨hpp, Or.inr hp4⟩
            have hcntq : Nat.count Q q = n := by
              have := count_Q_step hpQ hp5 hp4 hcnt (by omega : p < q) hno
              omega
            have htail := checkSteps_sound rest (n + 1) q endP
              (by omega) (by omega) (by omega) hqp (by omega)
              (by simpa only [Nat.add_eq] using h)
            refine ⟨htail.1, htail.2.1, htail.2.2.1, ?_, ?_⟩
            · simp only [List.length_cons]; omega
            · intro j hj1 hj2
              by_cases hjn : j = n
              · subst hjn
                have hPn : OMA.S_oeis_a244290.P j = p := by
                  change Nat.nth Q (j - 1) = p
                  have := Nat.nth_count hpQ
                  rwa [hcnt] at this
                rw [hPn]
                exact checkWit_sound hw
              · simp only [List.length_cons] at hj2
                exact htail.2.2.2.2 j (by omega) (by omega)

private def checkBlocks (n p endP : ℕ) : List (ℕ × ℕ × List Step) → Bool
  | [] => Nat.beq p endP
  | (cnt, midP, L) :: rest =>
    match Nat.beq L.length cnt with
    | false => false
    | true =>
      match checkSteps n p midP L with
      | false => false
      | true => checkBlocks (Nat.add n cnt) midP endP rest

private lemma checkBlocks_sound :
    ∀ (B : List (ℕ × ℕ × List Step)) (n tot p endP : ℕ),
      2 ≤ n → 5 ≤ p → p % 4 = 1 → p.Prime → Nat.count Q p = n - 1 →
      (B.map (fun b => b.1)).sum = tot →
      checkBlocks n p endP B = true →
      ∀ j, n ≤ j → j < n + tot →
        ∃ q : ℕ, q.Prime ∧ q < OMA.S_oeis_a244290.P j ^ 2 ∧ ∃ c d x y : ℤ,
          (q : ℤ) = x ^ 2 + y ^ 2 ∧ c ^ 2 + d ^ 2 = (OMA.S_oeis_a244290.P j : ℤ) ∧ c * x + d * y = 1
  | [], n, tot, p, endP, _, _, _, _, _, htot, _, j, h1, h2 => by
    simp only [List.map_nil, List.sum_nil] at htot; omega
  | (cnt, midP, L) :: rest, n, tot, p, endP, hn, hp5, hp4, hpp, hcnt, htot, h, j, h1, h2 => by
    dsimp only [checkBlocks] at h
    cases hlen : Nat.beq L.length cnt <;> rw [hlen] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hst : checkSteps n p midP L <;> rw [hst] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        have hL : L.length = cnt := Nat.eq_of_beq_eq_true hlen
        simp only [List.map_cons, List.sum_cons] at htot
        have hstep := checkSteps_sound L n p midP hn hp5 hp4 hpp hcnt hst
        by_cases hj : j < n + cnt
        · exact hstep.2.2.2.2 j h1 (by omega)
        · exact checkBlocks_sound rest (n + cnt) (tot - cnt) midP endP
            (by omega) hstep.2.1 hstep.2.2.1 hstep.1 (by omega)
            (by omega) (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)

set_option maxRecDepth 16000 in
private def witnessBlocks : List (ℕ × ℕ × List Step) := [
  (25, 269, [(2, 1, 2, false, 1, 1, .two), (1, 2, 3, false, 1, 1, .two), (3, 1, 4, false, 7, 2, .small), (2, 2, 5, false, 2, 1, .small), (1, 1, 6, true, 13, 2, .small), (3, 4, 5, false, 1, 1, .two), (2, 2, 7, true, 4, 1, .small), (3, 5, 6, false, 1, 1, .two), (4, 3, 8, true, 11, 4, .small), (2, 5, 8, false, 3, 2, .small), (1, 4, 9, false, 2, 1, .small), (2, 1, 10, true, 41, 4, .small), (1, 3, 10, true, 7, 2, .small), (6, 7, 8, false, 1, 1, .two), (3, 4, 11, false, 8, 3, .small), (2, 7, 10, true, 3, 2, .small), (4, 6, 11, true, 2, 1, .small), (2, 2, 13, false, 6, 1, .small), (3, 9, 10, false, 1, 1, .two), (1, 7, 12, false, 17, 10, .small), (8, 1, 14, false, 27, 2, .small), (1, 2, 15, false, 52, 7, .small), (2, 8, 13, false, 8, 5, .small), (4, 4, 15, true, 4, 1, .small), (3, 1, 16, true, 33, 2, .small)]),
  (25, 593, [(2, 10, 13, true, 30, 23, .small), (1, 9, 14, false, 3, 2, .small), (3, 5, 16, false, 19, 6, .small), (5, 2, 17, false, 42, 5, .small), (1, 12, 13, false, 1, 1, .two), (5, 11, 14, false, 5, 4, .small), (3, 9, 16, true, 25, 14, .small), (1, 5, 18, false, 7, 2, .small), (5, 8, 17, false, 2, 1, .small), (4, 7, 18, false, 5, 2, .small), (2, 10, 17, true, 12, 7, .small), (1, 6, 19, true, 16, 5, .small), (2, 1, 20, true, 81, 4, .small), (3, 3, 20, false, 13, 2, .small), (3, 14, 15, false, 1, 1, .two), (4, 12, 17, true, 10, 7, .small), (2, 7, 20, true, 23, 8, .small), (1, 4, 21, false, 26, 5, .small), (12, 10, 19, true, 2, 1, .small), (3, 5, 22, true, 53, 12, .small), (5, 11, 20, true, 11, 6, .small), (4, 10, 21, false, 2, 1, .small), (3, 14, 19, true, 72, 53, .small), (2, 13, 20, false, 3, 2, .small), (4, 1, 24, false, 47, 2, .small)]),
  (25, 937, [(2, 8, 23, true, 26, 9, .small), (3, 5, 24, true, 29, 6, .small), (1, 17, 18, false, 1, 1, .two), (6, 16, 19, true, 6, 5, .small), (3, 4, 25, false, 6, 1, .small), (2, 13, 22, true, 17, 10, .small), (3, 6, 25, false, 4, 1, .small), (1, 12, 23, true, 2, 1, .small), (6, 1, 26, false, 155, 6, .small), (2, 5, 26, true, 21, 4, .small), (6, 15, 22, true, 3, 2, .small), (6, 2, 27, true, 14, 1, .small), (1, 9, 26, true, 29, 10, .small), (2, 19, 20, false, 1, 1, .two), (1, 12, 25, false, 2, 1, .small), (6, 17, 22, true, 13, 10, .small), (3, 11, 26, false, 85, 36, .small), (3, 5, 28, true, 45, 8, .small), (2, 14, 25, false, 16, 9, .small), (6, 10, 27, false, 8, 3, .small), (1, 18, 23, false, 14, 11, .small), (5, 4, 29, false, 36, 5, .small), (1, 6, 29, false, 24, 5, .small), (12, 16, 25, false, 14, 9, .small), (2, 20, 23, false, 8, 7, .small)]),
  (25, 1249, [(1, 19, 24, false, 5, 4, .small), (3, 10, 29, false, 26, 9, .small), (6, 13, 28, false, 155, 72, (.lucas 7 [(2, 3, .two), (3, 1, .small), (1217, 1, .small)])), (5, 4, 31, true, 132, 17, .small), (3, 6, 31, true, 26, 5, .small), (1, 15, 28, false, 97, 52, .small), (2, 22, 23, false, 1, 1, .two), (3, 11, 30, true, 11, 4, .small), (4, 3, 32, true, 107, 10, .small), (3, 5, 32, true, 13, 2, .small), (2, 10, 31, false, 34, 11, .small), (6, 13, 30, true, 97, 42, .small), (1, 2, 33, false, 16, 1, .small), (3, 16, 29, true, 20, 11, .small), (2, 22, 25, true, 8, 7, .small), (3, 21, 26, true, 5, 4, .small), (6, 20, 27, false, 112, 83, .small), (7, 8, 33, false, 4, 1, .small), (3, 5, 34, false, 95, 14, .small), (2, 13, 32, true, 5, 2, .small), (3, 24, 25, false, 1, 1, .two), (1, 22, 27, true, 124, 101, .small), (3, 16, 31, true, 2, 1, .small), (2, 2, 35, false, 52, 3, .small), (3, 9, 34, false, 15, 4, .small)]),
  (25, 1669, [(7, 15, 32, true, 47, 22, .small), (3, 11, 34, true, 31, 10, .small), (2, 8, 35, true, 22, 5, .small), (1, 1, 36, true, 73, 2, .small), (5, 25, 26, false, 1, 1, .two), (10, 5, 36, true, 29, 4, .small), (3, 20, 31, true, 14, 9, .small), (2, 2, 37, true, 204, 11, (.lucas 5 [(2, 3, .two), (3, 1, .small), (37, 1, .small), (47, 1, .small)])), (7, 15, 34, false, 9, 4, .small), (5, 25, 28, true, 65, 58, .small), (1, 23, 30, false, 13, 10, .small), (5, 8, 37, false, 60, 13, .small), (7, 3, 38, true, 51, 4, .small), (2, 16, 35, true, 46, 21, .small), (1, 20, 33, true, 38, 23, .small), (14, 7, 38, false, 445, 82, (.lucas 2 [(2, 2, .two), (17, 1, .small), (3011, 1, .small)])), (1, 18, 35, true, 2, 1, .small), (11, 23, 32, false, 153, 110, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (269, 1, .small)])), (1, 21, 34, true, 13, 8, .small), (2, 1, 40, true, 561, 14, (.lucas 5 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (23, 1, .small), (163, 1, .small)])), (1, 3, 40, true, 27, 2, .small), (2, 13, 38, true, 41, 14, .small), (4, 10, 39, true, 4, 1, .small), (5, 26, 31, true, 6, 5, .small), (3, 19, 36, true, 19, 10, .small)]),
  (25, 2069, [(6, 15, 38, false, 5, 2, .small), (1, 18, 37, false, 2, 1, .small), (3, 4, 41, false, 10, 1, .small), (3, 22, 35, true, 8, 5, .small), (3, 11, 40, true, 51, 14, .small), (2, 17, 38, true, 9, 4, .small), (3, 29, 30, false, 1, 1, .two), (6, 27, 32, true, 19, 16, .small), (3, 16, 39, true, 100, 41, .small), (3, 5, 42, true, 17, 2, .small), (15, 24, 35, true, 334, 229, (.lucas 5 [(2, 2, .two), (7, 1, .small), (5857, 1, .small)])), (3, 30, 31, false, 1, 1, .two), (1, 28, 33, true, 46, 39, .small), (3, 14, 41, true, 44, 15, .small), (3, 17, 40, false, 47, 20, .small), (3, 26, 35, false, 74, 55, .small), (5, 8, 43, true, 242, 45, (.lucas 2 [(2, 2, .two), (3, 4, .small), (11, 1, .small), (17, 1, .small)])), (4, 13, 42, true, 181, 56, (.lucas 3 [(2, 3, .two), (7, 1, .small), (641, 1, .small)])), (6, 10, 43, false, 202, 47, (.lucas 2 [(2, 2, .two), (10753, 1, .small)])), (5, 23, 38, false, 33, 20, .small), (1, 12, 43, true, 18, 5, .small), (5, 29, 34, false, 75, 64, .small), (3, 9, 44, true, 137, 28, .small), (6, 2, 45, false, 112, 5, .small), (4, 17, 42, true, 5, 2, .small)]),
  (25, 2417, [(3, 25, 38, false, 3, 2, .small), (2, 20, 41, false, 2, 1, .small), (6, 8, 45, false, 28, 5, .small), (4, 32, 33, false, 1, 1, .two), (2, 23, 40, true, 87, 50, .small), (1, 29, 36, true, 5, 4, .small), (3, 5, 46, false, 55, 6, .small), (2, 28, 37, true, 226, 171, (.lucas 2 [(2, 2, .two), (3, 2, .small), (23, 1, .small), (97, 1, .small)])), (13, 15, 44, false, 41, 14, .small), (2, 2, 47, true, 24, 1, .small), (4, 14, 45, false, 16, 5, .small), (8, 11, 46, false, 25, 6, .small), (1, 30, 37, true, 58, 47, .small), (2, 8, 47, true, 6, 1, .small), (3, 16, 45, false, 194, 69, (.lucas 2 [(2, 2, .two), (3, 1, .small), (3533, 1, .small)])), (1, 23, 42, true, 11, 6, .small), (3, 19, 44, true, 139, 60, .small), (6, 10, 47, true, 80, 17, .small), (2, 22, 43, true, 2, 1, .small), (4, 15, 46, false, 49, 16, .small), (5, 26, 41, false, 52, 33, .small), (1, 21, 44, true, 21, 10, .small), (2, 34, 35, false, 1, 1, .two), (1, 25, 42, true, 205, 122, (.lucas 2 [(2, 2, .two), (41, 1, .small), (347, 1, .small)])), (6, 32, 37, false, 52, 45, .small)]),
  (25, 2801, [(5, 4, 49, false, 306, 25, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (1571, 1, .small)])), (1, 6, 49, true, 90, 11, .small), (8, 29, 40, false, 91, 66, .small), (1, 13, 48, true, 901, 244, (.lucas 3 [(2, 3, .two), (108917, 1, (.lucas 2 [(2, 2, .two), (73, 1, .small), (373, 1, .small)]))])), (11, 19, 46, true, 247, 102, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (541, 1, .small)])), (7, 35, 36, false, 1, 1, .two), (2, 7, 50, false, 57, 8, .small), (9, 21, 46, false, 35, 16, .small), (4, 17, 48, true, 113, 40, .small), (2, 20, 47, true, 40, 17, .small), (1, 4, 51, false, 38, 3, .small), (3, 11, 50, true, 91, 20, .small), (6, 28, 43, true, 20, 13, .small), (5, 16, 49, true, 46, 15, .small), (3, 34, 39, false, 8, 7, .small), (1, 33, 40, true, 97, 80, .small), (5, 22, 47, false, 32, 15, .small), (4, 3, 52, true, 35, 2, .small), (3, 5, 52, true, 333, 32, (.lucas 10 [(2, 3, .two), (3, 1, .small), (4663, 1, .small)])), (2, 25, 46, false, 11, 6, .small), (1, 30, 43, false, 10, 7, .small), (6, 7, 52, true, 15, 2, .small), (3, 29, 44, false, 3, 2, .small), (2, 17, 50, true, 153, 52, .small), (1, 14, 51, true, 62, 17, .small)]),
  (25, 3229, [(8, 20, 49, true, 76, 31, .small), (1, 23, 48, true, 71, 34, .small), (5, 34, 41, false, 6, 5, .small), (1, 16, 51, true, 16, 5, .small), (9, 19, 50, false, 221, 84, (.lucas 5 [(2, 3, .two), (3, 1, .small), (17, 1, .small), (137, 1, .small)])), (3, 31, 44, false, 17, 12, .small), (2, 10, 53, true, 122, 23, .small), (9, 1, 54, false, 539, 10, (.lucas 2 [(2, 2, .two), (5, 1, .small), (11, 1, .small), (1321, 1, .small)])), (1, 12, 53, false, 22, 5, .small), (3, 29, 46, false, 203, 128, (.lucas 3 [(2, 3, .two), (23, 1, .small), (313, 1, .small)])), (8, 37, 40, true, 13, 12, .small), (9, 20, 51, true, 74, 29, .small), (1, 11, 54, false, 157, 32, .small), (2, 4, 55, true, 14, 1, .small), (3, 32, 45, false, 52, 37, .small), (7, 6, 55, true, 46, 5, .small), (5, 8, 55, true, 392, 57, (.lucas 5 [(2, 4, .two), (3, 1, .small), (7, 1, .small), (467, 1, .small)])), (3, 30, 47, true, 58, 37, .small), (4, 39, 40, false, 1, 1, .two), (8, 1, 56, false, 335, 6, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (1871, 1, .small)])), (3, 12, 55, true, 78, 17, .small), (7, 34, 45, true, 94, 71, .small), (2, 20, 53, true, 8, 3, .small), (1, 9, 56, true, 25, 4, .small), (2, 14, 55, true, 4, 1, .small)]),
  (25, 3673, [(6, 27, 50, true, 163, 88, (.lucas 3 [(2, 3, .two), (4289, 1, .small)])), (1, 2, 57, false, 256, 9, (.lucas 13 [(2, 4, .two), (3, 1, .small), (1367, 1, .small)])), (11, 11, 56, true, 275, 54, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (11, 1, .small), (17, 1, .small)])), (3, 30, 49, false, 374, 229, (.lucas 2 [(2, 2, .two), (48079, 1, (.lucas 6 [(2, 1, .two), (3, 2, .small), (2671, 1, .small)]))])), (4, 8, 57, true, 50, 7, .small), (8, 25, 52, true, 25, 12, .small), (3, 15, 56, true, 15, 4, .small), (4, 3, 58, true, 271, 14, (.lucas 2 [(2, 2, .two), (41, 1, .small), (449, 1, .small)])), (6, 5, 58, true, 93, 8, .small), (5, 7, 58, true, 199, 24, (.lucas 10 [(2, 4, .two), (3, 4, .small), (31, 1, .small)])), (4, 27, 52, false, 77, 40, .small), (2, 40, 43, false, 158, 147, (.lucas 2 [(2, 2, .two), (3, 1, .small), (3881, 1, .small)])), (1, 39, 44, false, 185, 164, (.lucas 3 [(2, 6, .two), (5, 1, .small), (191, 1, .small)])), (2, 31, 50, true, 71, 44, .small), (12, 38, 45, true, 32, 27, .small), (3, 6, 59, true, 10, 1, .small), (1, 35, 48, false, 85, 62, .small), (2, 13, 58, false, 455, 102, (.lucas 2 [(2, 2, .two), (3, 1, .small), (18119, 1, .small)])), (4, 25, 54, true, 985, 456, (.lucas 7 [(2, 4, .two), (3, 1, .small), (5, 1, .small), (4909, 1, .small)])), (6, 34, 49, true, 62, 43, .small), (3, 10, 59, true, 6, 1, .small), (5, 28, 53, true, 36, 19, .small), (1, 42, 43, false, 1, 1, .two), (5, 41, 44, false, 15, 14, .small), (9, 39, 46, true, 59, 50, .small)]),
  (25, 4093, [(1, 37, 48, true, 13, 10, .small), (5, 14, 59, false, 80, 19, .small), (1, 36, 49, false, 132, 97, .small), (2, 26, 55, false, 74, 35, .small), (6, 30, 53, true, 1348, 763, (.lucas 3 [(2, 3, .two), (299909, 1, (.lucas 2 [(2, 2, .two), (7, 1, .small), (10711, 1, .small)]))])), (7, 22, 57, false, 272, 105, (.lucas 13 [(2, 4, .two), (3, 1, .small), (7, 1, .small), (11, 1, .small), (23, 1, .small)])), (2, 25, 56, true, 9, 4, .small), (6, 13, 60, true, 37, 8, .small), (1, 33, 52, true, 41, 26, .small), (6, 41, 46, true, 101, 90, .small), (3, 10, 61, false, 6, 1, .small), (5, 32, 53, true, 164, 99, (.lucas 5 [(2, 3, .two), (3, 1, .small), (11, 1, .small), (139, 1, .small)])), (6, 3, 62, false, 289, 14, (.lucas 2 [(2, 2, .two), (20929, 1, .small)])), (1, 31, 54, true, 115, 66, .small), (2, 20, 59, false, 174, 59, (.lucas 2 [(2, 2, .two), (3, 1, .small), (29, 1, .small), (97, 1, .small)])), (7, 17, 60, false, 7, 2, .small), (3, 14, 61, true, 292, 67, (.lucas 3 [(2, 3, .two), (13, 1, .small), (863, 1, .small)])), (15, 35, 52, true, 3, 2, .small), (3, 25, 58, true, 65, 28, .small), (3, 40, 49, true, 136, 111, (.lucas 5 [(2, 5, .two), (3, 2, .small), (107, 1, .small)])), (2, 13, 62, false, 763, 160, (.lucas 3 [(2, 3, .two), (7, 1, .small), (10853, 1, .small)])), (7, 39, 50, false, 141, 110, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (13, 1, .small), (41, 1, .small)])), (2, 32, 55, false, 12, 7, .small), (4, 24, 59, true, 32, 13, .small), (5, 37, 52, true, 45, 32, .small)]),
  (25, 4493, [(9, 27, 58, true, 159, 74, (.lucas 5 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (233, 1, .small)])), (1, 23, 60, false, 73, 28, .small), (5, 17, 62, false, 51, 14, .small), (1, 43, 48, true, 67, 60, .small), (5, 26, 59, false, 34, 15, .small), (6, 9, 64, true, 57, 8, .small), (4, 40, 51, false, 14, 11, .small), (3, 11, 64, true, 291, 50, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (1453, 1, .small)])), (3, 2, 65, true, 98, 3, .small), (3, 4, 65, false, 16, 1, .small), (2, 38, 53, true, 60, 43, .small), (3, 6, 65, true, 206, 19, (.lucas 2 [(2, 2, .two), (13, 1, .small), (823, 1, .small)])), (4, 32, 57, false, 16, 9, .small), (2, 8, 65, false, 138, 17, .small), (10, 24, 61, true, 150, 59, .small), (3, 44, 49, false, 10, 9, .small), (2, 43, 50, true, 107, 92, .small), (4, 1, 66, true, 265, 4, (.lucas 6 [(2, 5, .two), (5, 1, .small), (439, 1, .small)])), (6, 23, 62, true, 27, 10, .small), (3, 26, 61, true, 298, 127, (.lucas 2 [(2, 2, .two), (37, 1, .small), (709, 1, .small)])), (3, 40, 53, false, 102, 77, .small), (5, 14, 65, false, 116, 25, .small), (4, 29, 60, true, 269, 130, (.lucas 2 [(2, 2, .two), (5, 1, .small), (4463, 1, .small)])), (6, 19, 64, true, 155, 46, .small), (3, 16, 65, false, 4, 1, .small)]),
  (25, 4957, [(5, 2, 67, false, 100, 3, .small), (1, 47, 48, false, 1, 1, .two), (8, 46, 49, false, 82, 77, .small), (3, 18, 65, false, 18, 5, .small), (9, 31, 60, true, 31, 16, .small), (6, 41, 54, true, 245, 186, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (19, 1, .small), (83, 1, .small)])), (4, 30, 61, false, 2, 1, .small), (3, 34, 59, true, 92, 53, .small), (2, 5, 68, false, 27, 2, .small), (4, 39, 56, true, 135, 94, .small), (12, 7, 68, true, 175, 18, (.lucas 10 [(2, 2, .two), (3, 1, .small), (2579, 1, .small)])), (2, 25, 64, true, 169, 66, (.lucas 2 [(2, 2, .two), (3, 1, .small), (13, 1, .small), (211, 1, .small)])), (1, 45, 52, true, 37, 32, .small), (14, 37, 58, false, 47, 30, .small), (1, 42, 55, false, 72, 55, .small), (2, 13, 68, true, 21, 4, .small), (3, 24, 65, true, 84, 31, .small), (1, 18, 67, false, 160, 43, .small), (11, 41, 56, true, 713, 522, (.lucas 5 [(2, 2, .two), (3, 1, .small), (65071, 1, (.lucas 3 [(2, 1, .two), (3, 3, .small), (5, 1, .small), (241, 1, .small)]))])), (4, 10, 69, true, 76, 11, .small), (3, 34, 61, true, 70, 39, .small), (5, 20, 67, false, 10, 3, .small), (6, 3, 70, true, 47, 2, .small), (1, 33, 62, false, 635, 338, (.lucas 3 [(2, 2, .two), (7, 1, .small), (18481, 1, .small)])), (5, 29, 64, false, 75, 34, .small)]),
  (25, 5417, [(3, 14, 69, true, 74, 15, .small), (1, 37, 60, true, 13, 8, .small), (5, 22, 67, false, 472, 155, (.lucas 3 [(2, 3, .two), (30851, 1, (.lucas 2 [(2, 1, .two), (5, 2, .small), (617, 1, .small)]))])), (4, 32, 63, true, 2, 1, .small), (3, 28, 65, false, 58, 25, .small), (14, 11, 70, false, 89, 14, .small), (1, 6, 71, false, 130, 11, .small), (5, 40, 59, true, 90, 61, .small), (3, 50, 51, false, 1, 1, .two), (10, 48, 53, false, 244, 221, (.lucas 3 [(2, 3, .two), (19, 1, .small), (23, 1, .small), (31, 1, .small)])), (9, 23, 68, false, 473, 160, (.lucas 3 [(2, 4, .two), (15583, 1, .small)])), (2, 17, 70, true, 33, 8, .small), (3, 29, 66, false, 223, 98, (.lucas 2 [(2, 2, .two), (7, 1, .small), (13, 1, .small), (163, 1, .small)])), (6, 5, 72, false, 403, 28, (.lucas 3 [(2, 3, .two), (20399, 1, .small)])), (1, 7, 72, true, 103, 10, .small), (6, 14, 71, true, 350, 69, (.lucas 2 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (7, 1, .small), (101, 1, .small)])), (3, 19, 70, false, 641, 174, (.lucas 2 [(2, 2, .two), (3, 1, .small), (97, 1, .small), (379, 1, .small)])), (2, 28, 67, true, 146, 61, .small), (4, 41, 60, false, 79, 54, .small), (3, 16, 71, true, 466, 105, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (3803, 1, .small)])), (6, 50, 53, false, 18, 17, .small), (12, 2, 73, false, 36, 1, .small), (3, 34, 65, false, 86, 45, .small), (5, 8, 73, false, 228, 25, (.lucas 11 [(2, 7, .two), (3, 1, .small), (137, 1, .small)])), (1, 38, 63, true, 446, 269, (.lucas 2 [(2, 2, .two), (67819, 1, (.lucas 10 [(2, 1, .two), (3, 1, .small), (89, 1, .small), (127, 1, .small)]))]))]),
  (25, 5849, [(5, 44, 59, false, 358, 267, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (1511, 1, .small)])), (1, 26, 69, true, 8, 3, .small), (2, 20, 71, true, 316, 89, (.lucas 3 [(2, 8, .two), (421, 1, .small)])), (7, 43, 60, true, 67, 48, .small), (6, 1, 74, false, 147, 2, .small), (5, 5, 74, false, 355, 24, (.lucas 11 [(2, 3, .two), (3, 1, .small), (5, 2, .small), (211, 1, .small)])), (9, 36, 65, false, 724, 401, (.lucas 3 [(2, 4, .two), (31, 1, .small), (1381, 1, .small)])), (3, 9, 74, false, 115, 14, .small), (1, 40, 63, true, 52, 33, .small), (2, 47, 58, true, 79, 64, .small), (15, 35, 66, true, 215, 114, (.lucas 2 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (7, 1, .small), (47, 1, .small)])), (3, 4, 75, true, 94, 5, .small), (1, 18, 73, false, 4, 1, .small), (3, 44, 61, true, 470, 339, (.lucas 13 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (29, 1, .small), (193, 1, .small)])), (5, 38, 65, true, 12, 7, .small), (1, 8, 75, true, 122, 13, .small), (2, 43, 62, true, 75, 52, .small), (4, 15, 74, false, 69, 14, .small), (5, 26, 71, false, 30, 11, .small), (1, 51, 56, true, 123, 112, .small), (2, 29, 70, true, 169, 70, (.lucas 3 [(2, 2, .two), (5, 1, .small), (7, 1, .small), (239, 1, .small)])), (13, 50, 57, true, 8, 7, .small), (3, 5, 76, false, 91, 6, .small), (2, 22, 73, true, 10, 3, .small), (7, 14, 75, false, 166, 31, (.lucas 2 [(2, 2, .two), (7129, 1, .small)]))]),
  (25, 6301, [(2, 35, 68, true, 35, 18, .small), (1, 9, 76, true, 17, 2, .small), (2, 31, 70, false, 9, 4, .small), (3, 45, 62, true, 485, 352, (.lucas 6 [(2, 3, .two), (7, 1, .small), (11, 2, .small), (53, 1, .small)])), (4, 16, 75, true, 286, 61, (.lucas 2 [(2, 2, .two), (21379, 1, .small)])), (14, 11, 76, false, 69, 10, .small), (7, 52, 57, true, 148, 135, (.lucas 7 [(2, 6, .two), (3, 1, .small), (11, 1, .small), (19, 1, .small)])), (12, 50, 59, false, 46, 39, .small), (2, 10, 77, false, 100, 13, .small), (4, 41, 66, true, 293, 182, (.lucas 2 [(2, 2, .two), (7, 2, .small), (607, 1, .small)])), (5, 47, 62, false, 277, 210, (.lucas 2 [(2, 2, .two), (3, 1, .small), (10069, 1, .small)])), (4, 12, 77, false, 32, 5, .small), (3, 40, 67, true, 330, 197, (.lucas 2 [(2, 2, .two), (3, 2, .small), (11, 1, .small), (373, 1, .small)])), (3, 25, 74, true, 225, 76, (.lucas 13 [(2, 4, .two), (3, 1, .small), (5, 2, .small), (47, 1, .small)])), (2, 28, 73, true, 60, 23, .small), (3, 45, 64, false, 91, 64, .small), (10, 7, 78, true, 223, 20, (.lucas 3 [(2, 4, .two), (13, 1, .small), (241, 1, .small)])), (6, 53, 58, true, 81, 74, .small), (5, 34, 71, true, 94, 45, .small), (1, 21, 76, false, 275, 76, (.lucas 3 [(2, 3, .two), (5, 2, .small), (11, 1, .small), (37, 1, .small)])), (2, 50, 61, false, 660, 541, (.lucas 43 [(2, 3, .two), (3, 2, .small), (5, 1, .small), (7, 1, .small), (17, 2, .small)])), (7, 30, 73, true, 640, 263, (.lucas 3 [(2, 4, .two), (23, 1, .small), (1301, 1, .small)])), (3, 4, 79, true, 20, 1, .small), (2, 37, 70, true, 53, 28, .small), (6, 6, 79, false, 92, 7, .small)]),
  (25, 6701, [(4, 26, 75, true, 26, 9, .small), (3, 29, 74, true, 97, 38, .small), (2, 20, 77, true, 412, 107, (.lucas 3 [(2, 3, .two), (11, 1, .small), (29, 1, .small), (71, 1, .small)])), (4, 36, 71, true, 2, 1, .small), (2, 32, 73, false, 130, 57, .small), (3, 40, 69, true, 640, 371, (.lucas 3 [(2, 3, .two), (5, 1, .small), (13681, 1, .small)])), (4, 17, 78, false, 55, 12, .small), (2, 55, 58, true, 715, 678, (.lucas 2 [(2, 2, .two), (3, 1, .small), (80909, 1, (.lucas 2 [(2, 2, .two), (113, 1, .small), (179, 1, .small)]))])), (6, 54, 59, false, 720, 659, (.lucas 19 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (17, 1, .small), (467, 1, .small)])), (7, 39, 70, false, 61, 34, .small), (5, 7, 80, false, 137, 12, .small), (1, 50, 63, false, 160, 127, (.lucas 3 [(2, 8, .two), (163, 1, .small)])), (2, 43, 68, true, 155, 98, (.lucas 2 [(2, 2, .two), (7, 1, .small), (1201, 1, .small)])), (10, 9, 80, false, 231, 26, (.lucas 2 [(2, 2, .two), (3, 2, .small), (19, 1, .small), (79, 1, .small)])), (2, 11, 80, false, 29, 4, .small), (6, 48, 65, false, 88, 65, .small), (4, 37, 72, false, 35, 18, .small), (2, 13, 80, true, 677, 110, (.lucas 2 [(2, 2, .two), (7, 1, .small), (53, 1, .small), (317, 1, .small)])), (1, 4, 81, false, 20, 1, .small), (14, 41, 70, true, 181, 106, (.lucas 2 [(2, 2, .two), (17, 1, .small), (647, 1, .small)])), (4, 54, 61, true, 270, 239, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (11, 1, .small), (197, 1, .small)])), (2, 53, 62, true, 117, 100, .small), (3, 10, 81, true, 154, 19, .small), (4, 52, 63, true, 40, 33, .small), (3, 17, 80, false, 47, 10, .small)]),
  (25, 7193, [(2, 35, 74, true, 55, 26, .small), (6, 25, 78, false, 287, 92, (.lucas 3 [(2, 4, .two), (7, 1, .small), (811, 1, .small)])), (1, 3, 82, false, 109, 4, .small), (6, 31, 76, true, 103, 42, .small), (5, 19, 80, true, 59, 14, .small), (3, 34, 75, true, 64, 29, .small), (9, 48, 67, false, 60, 43, .small), (1, 30, 77, true, 18, 7, .small), (2, 47, 68, false, 81, 56, .small), (4, 21, 80, false, 99, 26, .small), (3, 56, 61, true, 378, 347, (.lucas 2 [(2, 2, .two), (3, 1, .small), (37, 1, .small), (593, 1, .small)])), (12, 55, 62, true, 115, 102, .small), (8, 26, 79, false, 240, 79, (.lucas 17 [(2, 5, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (19, 1, .small)])), (3, 15, 82, true, 175, 32, (.lucas 3 [(2, 5, .two), (23, 1, .small), (43, 1, .small)])), (4, 20, 81, false, 4, 1, .small), (5, 44, 71, false, 50, 31, .small), (1, 39, 74, true, 19, 10, .small), (3, 35, 76, true, 139, 64, .small), (11, 17, 82, true, 29, 6, .small), (3, 1, 84, false, 167, 2, (.lucas 2 [(2, 2, .two), (19, 1, .small), (367, 1, .small)])), (10, 38, 75, true, 2, 1, .small), (3, 47, 70, true, 3, 2, .small), (2, 55, 64, false, 121, 104, .small), (12, 27, 80, true, 83, 28, .small), (4, 11, 84, false, 397, 52, (.lucas 3 [(2, 3, .two), (29, 1, .small), (691, 1, .small)]))]),
  (25, 7577, [(5, 52, 67, false, 76, 59, .small), (4, 18, 83, true, 60, 13, .small), (2, 2, 85, true, 298, 7, (.lucas 2 [(2, 2, .two), (97, 1, .small), (229, 1, .small)])), (4, 26, 81, false, 190, 61, (.lucas 2 [(2, 2, .two), (5, 1, .small), (11, 1, .small), (181, 1, .small)])), (11, 23, 82, false, 2025, 568, (.lucas 7 [(2, 4, .two), (3, 4, .small), (3413, 1, .small)])), (3, 39, 76, false, 265, 136, (.lucas 3 [(2, 4, .two), (5, 1, .small), (1109, 1, .small)])), (3, 35, 78, true, 263, 118, (.lucas 2 [(2, 2, .two), (20773, 1, .small)])), (3, 60, 61, false, 1, 1, .two), (4, 58, 63, false, 164, 151, (.lucas 3 [(2, 5, .two), (1553, 1, .small)])), (5, 25, 82, true, 105, 32, .small), (6, 12, 85, true, 588, 83, (.lucas 5 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (2099, 1, .small)])), (6, 47, 72, true, 239, 156, (.lucas 5 [(2, 4, .two), (3, 1, .small), (1697, 1, .small)])), (4, 19, 84, true, 115, 26, .small), (6, 53, 68, false, 195, 152, (.lucas 7 [(2, 3, .two), (3, 3, .small), (283, 1, .small)])), (5, 41, 76, false, 975, 526, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 2, .small), (4091, 1, .small)])), (1, 9, 86, true, 325, 34, (.lucas 2 [(2, 2, .two), (5, 1, .small), (19, 1, .small), (281, 1, .small)])), (2, 16, 85, true, 526, 99, (.lucas 5 [(2, 2, .two), (3, 1, .small), (23873, 1, .small)])), (7, 33, 80, false, 223, 92, (.lucas 3 [(2, 4, .two), (3637, 1, .small)])), (3, 11, 86, false, 125, 16, .small), (2, 40, 77, true, 52, 27, .small), (1, 36, 79, true, 90, 41, .small), (2, 50, 71, false, 44, 31, .small), (3, 18, 85, false, 118, 25, .small), (3, 44, 75, true, 104, 61, .small), (1, 2, 87, false, 652, 15, (.lucas 26 [(2, 4, .two), (3, 1, .small), (8861, 1, .small)]))]),
  (25, 8017, [(3, 59, 64, false, 13, 12, .small), (8, 58, 65, false, 28, 25, .small), (7, 15, 86, true, 195, 34, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (653, 1, .small)])), (5, 55, 68, true, 455, 368, (.lucas 3 [(2, 4, .two), (17, 1, .small), (1259, 1, .small)])), (1, 10, 87, true, 148, 17, .small), (2, 28, 83, true, 86, 29, .small), (9, 25, 84, true, 121, 36, .small), (6, 34, 81, true, 112, 47, .small), (3, 46, 75, true, 106, 65, .small), (1, 3, 88, false, 469, 16, (.lucas 3 [(2, 3, .two), (27527, 1, .small)])), (8, 19, 86, false, 181, 40, (.lucas 3 [(2, 3, .two), (5, 1, .small), (859, 1, .small)])), (1, 30, 83, true, 202, 73, (.lucas 2 [(2, 2, .two), (19, 1, .small), (607, 1, .small)])), (6, 7, 88, true, 855, 68, (.lucas 11 [(2, 5, .two), (3, 1, .small), (79, 1, .small), (97, 1, .small)])), (3, 61, 64, false, 235, 224, (.lucas 3 [(2, 3, .two), (5, 2, .small), (17, 1, .small), (31, 1, .small)])), (3, 50, 73, true, 92, 63, .small), (3, 40, 79, true, 2, 1, .small), (5, 58, 67, true, 52, 45, .small), (1, 57, 68, false, 31, 26, .small), (6, 49, 74, false, 3, 2, .small), (8, 26, 85, true, 716, 219, (.lucas 31 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (47, 1, .small), (71, 1, .small)])), (1, 43, 78, false, 29, 16, .small), (3, 4, 89, true, 334, 15, (.lucas 2 [(2, 2, .two), (3, 5, .small), (5, 1, .small), (23, 1, .small)])), (11, 35, 82, true, 895, 382, (.lucas 2 [(2, 2, .two), (236737, 1, (.lucas 17 [(2, 6, .two), (3, 3, .small), (137, 1, .small)]))])), (4, 53, 72, false, 19, 14, .small), (2, 28, 85, true, 252, 83, (.lucas 5 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (419, 1, .small)]))]),
  (25, 8501, [(9, 31, 84, false, 65, 24, .small), (4, 22, 87, true, 4, 1, .small), (3, 62, 65, true, 108, 103, .small), (2, 41, 80, false, 519, 266, (.lucas 2 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (4049, 1, .small)])), (1, 60, 67, false, 48, 43, .small), (2, 37, 82, true, 625, 282, (.lucas 2 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (29, 1, .small), (193, 1, .small)])), (4, 1, 90, true, 361, 4, (.lucas 3 [(2, 5, .two), (4073, 1, .small)])), (11, 14, 89, true, 70, 11, .small), (12, 40, 81, false, 2, 1, .small), (3, 55, 72, true, 55, 42, .small), (3, 11, 90, true, 131, 16, .small), (1, 48, 77, false, 8, 5, .small), (8, 29, 86, true, 89, 30, .small), (1, 13, 90, false, 1163, 168, (.lucas 5 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (8219, 1, .small)])), (5, 23, 88, false, 329, 86, (.lucas 2 [(2, 2, .two), (28909, 1, (.lucas 2 [(2, 2, .two), (3, 2, .small), (11, 1, .small), (73, 1, .small)]))])), (1, 47, 78, true, 395, 238, (.lucas 2 [(2, 2, .two), (79, 1, .small), (673, 1, .small)])), (5, 4, 91, false, 796, 35, (.lucas 15 [(2, 3, .two), (5, 1, .small), (59, 1, .small), (269, 1, .small)])), (3, 6, 91, true, 76, 5, .small), (6, 52, 75, false, 62, 43, .small), (4, 28, 87, false, 494, 159, (.lucas 2 [(2, 2, .two), (3, 2, .small), (7481, 1, .small)])), (2, 25, 88, false, 7, 2, .small), (3, 51, 76, true, 3, 2, .small), (10, 17, 90, true, 53, 10, .small), (8, 50, 77, false, 20, 13, .small), (10, 19, 90, false, 161, 34, .small)]),
  (25, 8929, [(3, 55, 74, true, 35, 26, .small), (2, 7, 92, true, 79, 6, .small), (4, 36, 85, true, 26, 11, .small), (9, 16, 91, true, 438, 77, (.lucas 2 [(2, 2, .two), (3, 1, .small), (16481, 1, .small)])), (2, 43, 82, true, 1251, 656, (.lucas 5 [(2, 3, .two), (3, 2, .small), (7, 1, .small), (37, 1, .small), (107, 1, .small)])), (4, 65, 66, false, 1, 1, .two), (3, 26, 89, false, 154, 45, .small), (5, 47, 80, false, 17, 10, .small), (3, 23, 90, false, 313, 80, (.lucas 3 [(2, 4, .two), (11, 1, .small), (593, 1, .small)])), (7, 60, 71, false, 84, 71, .small), (2, 38, 85, false, 38, 17, .small), (1, 46, 81, true, 118, 67, .small), (2, 20, 91, false, 50, 11, .small), (1, 15, 92, false, 233, 38, (.lucas 2 [(2, 2, .two), (13933, 1, .small)])), (5, 58, 73, true, 326, 259, (.lucas 2 [(2, 2, .two), (19, 1, .small), (2281, 1, .small)])), (6, 8, 93, false, 58, 5, .small), (1, 41, 84, true, 41, 20, .small), (3, 50, 79, false, 346, 219, (.lucas 7 [(2, 2, .two), (3, 1, .small), (89, 1, .small), (157, 1, .small)])), (2, 17, 92, false, 487, 90, (.lucas 7 [(2, 2, .two), (3, 4, .small), (757, 1, .small)])), (15, 56, 75, false, 454, 339, (.lucas 2 [(2, 2, .two), (3, 1, .small), (31, 1, .small), (863, 1, .small)])), (4, 30, 89, false, 86, 29, .small), (3, 1, 94, false, 1879, 20, (.lucas 3 [(2, 5, .two), (5, 1, .small), (29, 1, .small), (761, 1, .small)])), (3, 65, 68, false, 23, 22, .small), (8, 5, 94, false, 75, 4, .small), (9, 53, 78, false, 259, 176, (.lucas 3 [(2, 3, .two), (7, 1, .small), (17, 1, .small), (103, 1, .small)]))]),
  (25, 9349, [(1, 60, 73, false, 118, 97, .small), (2, 47, 82, false, 157, 90, (.lucas 2 [(2, 2, .two), (3, 1, .small), (2729, 1, .small)])), (7, 29, 90, false, 31, 10, .small), (8, 35, 88, false, 5, 2, .small), (3, 51, 80, false, 229, 146, (.lucas 2 [(2, 2, .two), (18439, 1, .small)])), (4, 38, 87, false, 190, 83, (.lucas 2 [(2, 2, .two), (11, 1, .small), (977, 1, .small)])), (3, 2, 95, false, 142, 3, .small), (2, 4, 95, true, 24, 1, .small), (15, 20, 93, true, 200, 43, (.lucas 3 [(2, 3, .two), (5231, 1, .small)])), (6, 55, 78, false, 17, 12, .small), (1, 22, 93, true, 334, 79, (.lucas 2 [(2, 2, .two), (7, 2, .small), (601, 1, .small)])), (5, 64, 71, true, 10, 9, .small), (1, 54, 79, true, 60, 41, .small), (3, 44, 85, true, 114, 59, .small), (2, 62, 73, true, 418, 355, (.lucas 3 [(2, 2, .two), (7, 1, .small), (23, 1, .small), (467, 1, .small)])), (7, 30, 91, false, 276, 91, (.lucas 5 [(2, 3, .two), (3, 3, .small), (17, 1, .small), (23, 1, .small)])), (3, 53, 80, false, 3, 2, .small), (5, 14, 95, true, 34, 5, .small), (4, 5, 96, true, 461, 24, (.lucas 10 [(2, 3, .two), (3, 1, .small), (13, 1, .small), (683, 1, .small)])), (5, 59, 76, true, 67, 52, .small), (1, 21, 94, false, 179, 40, (.lucas 3 [(2, 3, .two), (5, 1, .small), (29, 2, .small)])), (3, 16, 95, true, 6, 1, .small), (11, 58, 77, false, 458, 345, (.lucas 2 [(2, 2, .two), (3, 2, .small), (9133, 1, .small)])), (1, 11, 96, false, 349, 40, (.lucas 3 [(2, 3, .two), (5, 2, .small), (617, 1, .small)])), (2, 46, 85, false, 194, 105, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (811, 1, .small)]))]),
  (25, 9817, [(7, 18, 95, true, 132, 25, .small), (5, 56, 79, false, 134, 95, .small), (4, 66, 71, true, 156, 145, (.lucas 11 [(2, 4, .two), (3, 4, .small), (5, 1, .small), (7, 1, .small)])), (2, 2, 97, true, 728, 15, (.lucas 19 [(2, 5, .two), (3, 2, .small), (7, 1, .small), (263, 1, .small)])), (3, 45, 86, true, 65, 34, .small), (1, 28, 93, true, 10, 3, .small), (6, 34, 91, false, 8, 3, .small), (3, 25, 94, false, 15, 4, .small), (6, 8, 97, true, 182, 15, (.lucas 2 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (397, 1, .small)])), (6, 61, 76, true, 5, 4, .small), (3, 40, 89, true, 336, 151, (.lucas 10 [(2, 4, .two), (3, 1, .small), (11, 1, .small), (257, 1, .small)])), (17, 53, 82, true, 557, 360, (.lucas 13 [(2, 3, .two), (3, 2, .small), (41, 1, .small), (149, 1, .small)])), (3, 24, 95, true, 4, 1, .small), (4, 3, 98, false, 65, 2, .small), (5, 5, 98, false, 627, 32, (.lucas 5 [(2, 3, .two), (3, 1, .small), (11, 1, .small), (1493, 1, .small)])), (3, 57, 80, false, 407, 290, (.lucas 2 [(2, 2, .two), (29, 1, .small), (2153, 1, .small)])), (4, 69, 70, false, 1, 1, .two), (3, 29, 94, true, 389, 120, (.lucas 14 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (1381, 1, .small)])), (2, 35, 92, false, 205, 78, (.lucas 2 [(2, 2, .two), (3, 1, .small), (19, 1, .small), (211, 1, .small)])), (6, 56, 81, true, 68, 47, .small), (3, 64, 75, true, 34, 29, .small), (4, 18, 97, true, 512, 95, (.lucas 3 [(2, 6, .two), (19, 1, .small), (223, 1, .small)])), (5, 55, 82, true, 3, 2, .small), (3, 45, 88, false, 43, 22, .small), (9, 41, 90, false, 79, 36, .small)]),
  (25, 10321, [(3, 4, 99, true, 124, 5, .small), (1, 15, 98, false, 13, 2, .small), (6, 37, 92, true, 5, 2, .small), (11, 44, 89, false, 2, 1, .small), (7, 10, 99, true, 10, 1, .small), (3, 52, 85, true, 528, 323, (.lucas 5 [(2, 3, .two), (3, 2, .small), (17, 1, .small), (313, 1, .small)])), (2, 70, 71, false, 1, 1, .two), (6, 43, 90, true, 247, 118, (.lucas 2 [(2, 2, .two), (11, 1, .small), (13, 1, .small), (131, 1, .small)])), (9, 57, 82, false, 187, 130, (.lucas 2 [(2, 2, .two), (12967, 1, .small)])), (7, 3, 100, true, 67, 2, .small), (6, 46, 89, true, 60, 31, .small), (2, 35, 94, true, 231, 86, (.lucas 2 [(2, 2, .two), (3, 1, .small), (61, 1, .small), (83, 1, .small)])), (6, 50, 87, false, 40, 23, .small), (10, 38, 93, true, 350, 143, (.lucas 2 [(2, 2, .two), (13, 1, .small), (2749, 1, .small)])), (2, 23, 98, false, 213, 50, (.lucas 2 [(2, 2, .two), (3, 1, .small), (3989, 1, .small)])), (7, 54, 85, true, 244, 155, (.lucas 3 [(2, 3, .two), (5, 1, .small), (2089, 1, .small)])), (2, 13, 100, true, 77, 10, .small), (1, 31, 96, true, 31, 10, .small), (3, 34, 95, true, 584, 209, (.lucas 3 [(2, 5, .two), (11, 1, .small), (1093, 1, .small)])), (15, 28, 97, true, 246, 71, (.lucas 5 [(2, 2, .two), (3, 3, .small), (607, 1, .small)])), (5, 58, 83, false, 10, 7, .small), (4, 52, 87, false, 92, 55, .small), (3, 17, 100, false, 47, 8, .small), (3, 10, 101, false, 10, 1, .small), (2, 43, 92, true, 291, 136, (.lucas 10 [(2, 3, .two), (3, 2, .small), (1433, 1, .small)]))]),
  (25, 10853, [(3, 36, 95, false, 314, 119, (.lucas 2 [(2, 2, .two), (7, 1, .small), (4027, 1, .small)])), (1, 27, 98, false, 225, 62, (.lucas 2 [(2, 2, .two), (3, 2, .small), (17, 1, .small), (89, 1, .small)])), (5, 64, 79, true, 100, 81, .small), (3, 39, 94, false, 805, 334, (.lucas 2 [(2, 2, .two), (5, 1, .small), (163, 1, .small), (233, 1, .small)])), (15, 63, 80, false, 193, 152, (.lucas 3 [(2, 6, .two), (23, 1, .small), (41, 1, .small)])), (1, 5, 102, true, 245, 12, (.lucas 11 [(2, 3, .two), (3, 1, .small), (23, 1, .small), (109, 1, .small)])), (5, 32, 97, true, 288, 95, (.lucas 13 [(2, 6, .two), (3, 1, .small), (479, 1, .small)])), (1, 7, 102, true, 1399, 96, (.lucas 5 [(2, 4, .two), (3, 1, .small), (71, 1, .small), (577, 1, .small)])), (5, 16, 101, true, 726, 115, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 2, .small), (1801, 1, .small)])), (6, 26, 99, true, 80, 21, .small), (3, 49, 90, false, 11, 6, .small), (4, 72, 73, false, 1, 1, .two), (15, 23, 100, false, 1513, 348, (.lucas 10 [(2, 5, .two), (3, 2, .small), (8369, 1, .small)])), (2, 58, 85, true, 22, 15, .small), (1, 66, 79, true, 6, 5, .small), (3, 20, 101, false, 106, 21, .small), (11, 2, 103, false, 566, 11, (.lucas 2 [(2, 2, .two), (13, 1, .small), (6163, 1, .small)])), (13, 64, 81, true, 262, 207, (.lucas 5 [(2, 2, .two), (3, 2, .small), (19, 1, .small), (163, 1, .small)])), (5, 10, 103, false, 72, 7, .small), (1, 27, 100, true, 563, 152, (.lucas 3 [(2, 3, .two), (42509, 1, (.lucas 2 [(2, 2, .two), (10627, 1, .small)]))])), (5, 62, 83, false, 336, 251, (.lucas 10 [(2, 3, .two), (3, 2, .small), (7, 1, .small), (349, 1, .small)])), (7, 12, 103, true, 558, 65, (.lucas 10 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (13, 1, .small), (17, 2, .small)])), (2, 50, 91, false, 20, 11, .small), (12, 42, 95, false, 1002, 443, (.lucas 2 [(2, 2, .two), (3, 1, .small), (29, 1, .small), (3449, 1, .small)])), (4, 54, 89, true, 150, 91, (.lucas 2 [(2, 2, .two), (3, 4, .small), (5, 1, .small), (19, 1, .small)]))]),
  (25, 11329, [(2, 38, 97, false, 74, 29, .small), (7, 45, 94, false, 71, 34, .small), (5, 67, 80, false, 117, 98, .small), (7, 53, 90, true, 17, 10, .small), (3, 11, 104, true, 435, 46, (.lucas 2 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (1063, 1, .small)])), (2, 65, 82, true, 217, 172, (.lucas 3 [(2, 7, .two), (599, 1, .small)])), (4, 34, 99, false, 230, 79, (.lucas 3 [(2, 2, .two), (5, 1, .small), (2957, 1, .small)])), (5, 37, 98, true, 53, 20, .small), (16, 57, 88, true, 105, 68, .small), (3, 56, 89, false, 294, 185, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (2011, 1, .small)])), (6, 62, 85, true, 48, 35, .small), (5, 22, 103, false, 426, 91, (.lucas 5 [(2, 2, .two), (3, 3, .small), (7, 1, .small), (251, 1, .small)])), (1, 72, 77, false, 262, 245, (.lucas 2 [(2, 2, .two), (19, 1, .small), (1693, 1, .small)])), (8, 61, 86, true, 141, 100, (.lucas 7 [(2, 3, .two), (3, 2, .small), (5, 1, .small), (83, 1, .small)])), (3, 50, 93, false, 292, 157, (.lucas 3 [(2, 3, .two), (11, 1, .small), (1249, 1, .small)])), (3, 69, 80, true, 109, 94, .small), (1, 42, 97, false, 30, 13, .small), (5, 19, 104, false, 405, 74, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 3, .small), (113, 1, .small)])), (4, 54, 91, true, 332, 197, (.lucas 3 [(2, 3, .two), (13, 1, .small), (1433, 1, .small)])), (11, 67, 82, true, 1055, 862, (.lucas 2 [(2, 2, .two), (37, 1, .small), (12541, 1, .small)])), (1, 21, 104, false, 515, 104, (.lucas 3 [(2, 3, .two), (5, 1, .small), (67, 1, .small), (103, 1, .small)])), (3, 5, 106, true, 509, 24, (.lucas 5 [(2, 3, .two), (3, 1, .small), (31, 1, .small), (349, 1, .small)])), (11, 53, 92, true, 125, 72, .small), (1, 9, 106, false, 471, 40, (.lucas 17 [(2, 4, .two), (3, 1, .small), (5, 1, .small), (7, 2, .small), (19, 1, .small)])), (2, 64, 85, false, 2206, 1661, (.lucas 2 [(2, 2, .two), (521, 1, .small), (3659, 1, .small)]))]),
  (25, 11897, [(6, 48, 95, true, 2, 1, .small), (4, 52, 93, true, 778, 435, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (13, 1, .small), (463, 1, .small)])), (6, 37, 100, false, 27, 10, .small), (11, 28, 103, true, 710, 193, (.lucas 2 [(2, 2, .two), (17, 1, .small), (19, 1, .small), (419, 1, .small)])), (13, 51, 94, false, 317, 172, (.lucas 3 [(2, 3, .two), (71, 1, .small), (229, 1, .small)])), (2, 55, 92, true, 87, 52, .small), (13, 36, 101, false, 620, 221, (.lucas 3 [(2, 3, .two), (5, 1, .small), (10831, 1, .small)])), (11, 10, 107, false, 32, 3, .small), (1, 12, 107, true, 330, 37, (.lucas 2 [(2, 2, .two), (3, 3, .small), (1021, 1, .small)])), (5, 19, 106, false, 145, 26, .small), (1, 49, 96, true, 145, 74, .small), (3, 65, 86, true, 45, 34, .small), (6, 32, 103, true, 338, 105, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (13, 1, .small), (73, 1, .small)])), (5, 29, 104, false, 43, 12, .small), (1, 21, 106, true, 101, 20, .small), (2, 41, 100, false, 39, 16, .small), (3, 5, 108, false, 907, 42, (.lucas 2 [(2, 2, .two), (3, 1, .small), (23, 1, .small), (29, 1, .small), (103, 1, .small)])), (4, 26, 105, false, 4, 1, .small), (15, 74, 79, true, 142, 133, (.lucas 2 [(2, 2, .two), (9463, 1, .small)])), (3, 31, 104, true, 671, 200, (.lucas 6 [(2, 8, .two), (5, 1, .small), (383, 1, .small)])), (3, 70, 83, false, 32, 27, .small), (3, 40, 101, false, 154, 61, .small), (2, 47, 98, false, 25, 12, .small), (3, 61, 90, false, 59, 40, .small), (16, 13, 108, false, 299, 36, (.lucas 5 [(2, 3, .two), (3, 1, .small), (3779, 1, .small)]))]),
  (25, 12301, [(3, 4, 109, true, 82, 3, .small), (6, 50, 97, true, 518, 267, (.lucas 2 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (13, 1, .small), (311, 1, .small)])), (2, 22, 107, true, 180, 37, (.lucas 11 [(2, 3, .two), (3, 2, .small), (7, 1, .small), (67, 1, .small)])), (3, 54, 95, true, 424, 241, (.lucas 3 [(2, 5, .two), (7433, 1, .small)])), (4, 17, 108, true, 89, 14, .small), (3, 65, 88, true, 65, 48, .small), (14, 10, 109, true, 556, 51, (.lucas 5 [(2, 3, .two), (3, 1, .small), (31, 1, .small), (419, 1, .small)])), (1, 74, 81, true, 104, 95, .small), (2, 35, 104, false, 309, 104, (.lucas 5 [(2, 3, .two), (3, 1, .small), (43, 1, .small), (103, 1, .small)])), (6, 32, 105, false, 82, 25, .small), (6, 72, 83, true, 98, 85, .small), (1, 71, 84, true, 71, 60, .small), (2, 1, 110, false, 439, 4, (.lucas 3 [(2, 5, .two), (19, 1, .small), (317, 1, .small)])), (1, 3, 110, false, 73, 2, .small), (9, 52, 97, true, 28, 15, .small), (2, 7, 110, false, 157, 10, .small), (1, 69, 86, true, 5, 4, .small), (9, 56, 95, false, 134, 79, .small), (11, 31, 106, true, 171, 50, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (23, 2, .small)])), (3, 55, 96, true, 391, 224, (.lucas 3 [(2, 4, .two), (7, 3, .small), (37, 1, .small)])), (4, 43, 102, true, 427, 180, (.lucas 13 [(2, 3, .two), (3, 1, .small), (23, 1, .small), (389, 1, .small)])), (2, 13, 110, true, 17, 2, .small), (1, 66, 89, false, 654, 485, (.lucas 13 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (29, 1, .small), (127, 1, .small)])), (2, 20, 109, false, 594, 109, (.lucas 5 [(2, 2, .two), (3, 3, .small), (11, 1, .small), (307, 1, .small)])), (3, 25, 108, true, 337, 78, (.lucas 2 [(2, 2, .two), (3, 1, .small), (13, 2, .small), (59, 1, .small)]))]),
  (25, 12697, [(7, 50, 99, true, 2, 1, .small), (11, 77, 80, false, 187, 180, (.lucas 19 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (401, 1, .small)])), (1, 42, 103, true, 130, 53, .small), (6, 64, 91, true, 64, 45, .small), (2, 49, 100, false, 151, 74, (.lucas 2 [(2, 2, .two), (7069, 1, .small)])), (1, 72, 85, true, 98, 83, .small), (2, 53, 98, false, 355, 192, (.lucas 7 [(2, 3, .two), (3, 1, .small), (11, 1, .small), (617, 1, .small)])), (3, 10, 111, false, 344, 31, (.lucas 3 [(2, 9, .two), (233, 1, .small)])), (1, 63, 92, true, 111, 76, .small), (5, 71, 86, true, 63, 52, .small), (4, 24, 109, true, 50, 11, .small), (6, 32, 107, false, 10, 3, .small), (5, 41, 104, true, 553, 218, (.lucas 2 [(2, 2, .two), (7, 1, .small), (12619, 1, .small)])), (6, 14, 111, false, 658, 83, (.lucas 3 [(2, 2, .two), (7, 1, .small), (23, 1, .small), (683, 1, .small)])), (3, 21, 110, true, 21, 4, .small), (4, 3, 112, false, 1269, 34, (.lucas 5 [(2, 2, .two), (3, 1, .small), (134293, 1, (.lucas 7 [(2, 2, .two), (3, 1, .small), (19, 2, .small), (31, 1, .small)]))])), (2, 5, 112, true, 45, 2, .small), (3, 16, 111, false, 770, 111, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (11, 1, .small), (131, 1, .small)])), (3, 67, 90, false, 137, 102, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (13, 1, .small), (17, 1, .small)])), (3, 51, 100, true, 451, 230, (.lucas 2 [(2, 2, .two), (5, 2, .small), (11, 1, .small), (233, 1, .small)])), (6, 47, 102, false, 217, 100, (.lucas 3 [(2, 8, .two), (223, 1, .small)])), (1, 66, 91, true, 40, 29, .small), (3, 79, 80, false, 1, 1, .two), (9, 77, 82, true, 49, 46, .small), (2, 65, 92, true, 17, 12, .small)]),
  (25, 13217, [(4, 59, 96, false, 13, 8, .small), (2, 13, 112, false, 379, 44, (.lucas 3 [(2, 3, .two), (31, 1, .small), (587, 1, .small)])), (9, 20, 111, true, 1160, 209, (.lucas 3 [(2, 5, .two), (5, 1, .small), (19, 1, .small), (457, 1, .small)])), (6, 39, 106, true, 299, 110, (.lucas 2 [(2, 2, .two), (5, 3, .small), (7, 1, .small), (29, 1, .small)])), (7, 30, 109, true, 40, 11, .small), (3, 53, 100, true, 1717, 910, (.lucas 2 [(2, 2, .two), (13, 1, .small), (101, 1, .small), (719, 1, .small)])), (2, 70, 89, true, 14, 11, .small), (3, 27, 110, false, 277, 68, (.lucas 3 [(2, 3, .two), (10169, 1, .small)])), (3, 45, 104, true, 245, 106, (.lucas 3 [(2, 2, .two), (5, 1, .small), (7, 1, .small), (509, 1, .small)])), (9, 57, 98, false, 55, 32, .small), (1, 35, 108, false, 685, 222, (.lucas 7 [(2, 2, .two), (3, 3, .small), (4801, 1, .small)])), (6, 38, 107, false, 290, 103, (.lucas 2 [(2, 2, .two), (23677, 1, .small)])), (6, 41, 106, true, 393, 152, (.lucas 7 [(2, 4, .two), (3, 4, .small), (137, 1, .small)])), (3, 29, 110, true, 569, 150, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (29, 1, .small), (199, 1, .small)])), (5, 67, 92, true, 195, 142, (.lucas 6 [(2, 2, .two), (3, 1, .small), (13, 1, .small), (373, 1, .small)])), (7, 78, 83, true, 282, 265, (.lucas 2 [(2, 2, .two), (3, 1, .small), (12479, 1, .small)])), (2, 76, 85, false, 274, 245, (.lucas 2 [(2, 2, .two), (5, 2, .small), (7, 1, .small), (193, 1, .small)])), (6, 60, 97, false, 312, 193, (.lucas 10 [(2, 6, .two), (3, 1, .small), (701, 1, .small)])), (1, 37, 108, false, 1115, 382, (.lucas 2 [(2, 2, .two), (347287, 1, (.lucas 6 [(2, 1, .two), (3, 1, .small), (57881, 1, (.lucas 3 [(2, 3, .two), (5, 1, .small), (1447, 1, .small)]))]))])), (3, 34, 109, false, 16, 5, .small), (11, 40, 107, false, 8, 3, .small), (4, 18, 113, false, 408, 65, (.lucas 22 [(2, 6, .two), (3, 1, .small), (7, 1, .small), (127, 1, .small)])), (3, 50, 103, true, 480, 233, (.lucas 7 [(2, 4, .two), (3, 3, .small), (659, 1, .small)])), (14, 64, 95, false, 1566, 1055, (.lucas 11 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (7, 1, .small), (13, 1, .small), (653, 1, .small)])), (10, 36, 109, false, 112, 37, .small)]),
  (25, 13681, [(3, 49, 104, true, 17, 8, .small), (3, 2, 115, true, 748, 13, (.lucas 3 [(2, 3, .two), (69959, 1, (.lucas 7 [(2, 1, .two), (7, 1, .small), (19, 1, .small), (263, 1, .small)]))])), (2, 4, 115, true, 604, 21, (.lucas 5 [(2, 3, .two), (3, 3, .small), (19, 1, .small), (89, 1, .small)])), (12, 57, 100, false, 207, 118, (.lucas 2 [(2, 2, .two), (3, 2, .small), (19, 1, .small), (83, 1, .small)])), (3, 79, 84, false, 353, 332, (.lucas 3 [(2, 4, .two), (13, 1, .small), (1129, 1, .small)])), (1, 78, 85, false, 158, 145, (.lucas 2 [(2, 2, .two), (11497, 1, .small)])), (6, 52, 103, true, 2, 1, .small), (11, 56, 101, true, 900, 499, (.lucas 13 [(2, 3, .two), (3, 1, .small), (5, 3, .small), (353, 1, .small)])), (4, 66, 95, true, 416, 289, (.lucas 3 [(2, 6, .two), (19, 1, .small), (211, 1, .small)])), (5, 74, 89, false, 6, 5, .small), (1, 51, 104, true, 1195, 586, (.lucas 3 [(2, 2, .two), (5, 1, .small), (7, 1, .small), (12653, 1, .small)])), (5, 14, 115, true, 74, 9, .small), (4, 65, 96, false, 511, 346, (.lucas 2 [(2, 2, .two), (19, 1, .small), (5011, 1, .small)])), (3, 1, 116, true, 233, 2, (.lucas 2 [(2, 2, .two), (7, 2, .small), (277, 1, .small)])), (2, 37, 110, true, 333, 112, (.lucas 5 [(2, 3, .two), (3, 1, .small), (37, 1, .small), (139, 1, .small)])), (9, 34, 111, true, 160, 49, (.lucas 3 [(2, 5, .two), (5, 3, .small), (7, 1, .small)])), (6, 43, 108, false, 5, 2, .small), (4, 9, 116, true, 129, 10, .small), (6, 28, 113, false, 4, 1, .small), (5, 11, 116, true, 443, 42, (.lucas 5 [(2, 2, .two), (3, 1, .small), (29, 1, .small), (569, 1, .small)])), (4, 69, 94, true, 485, 356, (.lucas 6 [(2, 3, .two), (5, 1, .small), (9049, 1, .small)])), (5, 82, 83, false, 1, 1, .two), (4, 33, 112, false, 319, 94, (.lucas 2 [(2, 2, .two), (43, 1, .small), (643, 1, .small)])), (5, 68, 95, true, 102, 73, .small), (3, 30, 113, true, 840, 223, (.lucas 19 [(2, 7, .two), (3, 1, .small), (7, 1, .small), (281, 1, .small)]))]),
  (25, 14173, [(3, 15, 116, true, 31, 4, .small), (1, 2, 117, true, 644, 11, (.lucas 3 [(2, 3, .two), (13, 1, .small), (3989, 1, .small)])), (3, 76, 89, true, 130, 111, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (487, 1, .small)])), (3, 22, 115, true, 68, 13, .small), (2, 61, 100, true, 141, 86, .small), (7, 52, 105, false, 2, 1, .small), (6, 74, 91, false, 348, 283, (.lucas 5 [(2, 3, .two), (3, 1, .small), (83, 1, .small), (101, 1, .small)])), (2, 41, 110, false, 279, 104, (.lucas 5 [(2, 4, .two), (3, 1, .small), (1847, 1, .small)])), (10, 10, 117, true, 550, 47, (.lucas 2 [(2, 2, .two), (17, 1, .small), (4481, 1, .small)])), (3, 65, 98, false, 3, 2, .small), (8, 55, 104, false, 329, 174, (.lucas 6 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (17, 1, .small), (97, 1, .small)])), (1, 47, 108, false, 841, 366, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (6373, 1, .small)])), (6, 71, 94, false, 45, 34, .small), (3, 26, 115, false, 84, 19, .small), (2, 37, 112, true, 109, 36, .small), (3, 40, 111, true, 136, 49, .small), (16, 3, 118, true, 315, 8, (.lucas 26 [(2, 3, .two), (3, 2, .small), (7, 1, .small), (197, 1, .small)])), (3, 46, 109, false, 154, 65, (.lucas 2 [(2, 2, .two), (5, 1, .small), (11, 1, .small), (127, 1, .small)])), (5, 28, 115, true, 152, 37, .small), (1, 77, 90, false, 547, 468, (.lucas 5 [(2, 3, .two), (3, 1, .small), (11, 1, .small), (13, 1, .small), (151, 1, .small)])), (6, 68, 97, true, 10, 7, .small), (6, 76, 91, true, 6, 5, .small), (17, 25, 116, true, 65, 14, .small), (1, 15, 118, false, 645, 82, (.lucas 2 [(2, 2, .two), (3, 2, .small), (11743, 1, .small)])), (5, 52, 107, false, 286, 139, (.lucas 2 [(2, 2, .two), (17, 1, .small), (1487, 1, .small)]))]),
  (25, 14653, [(1, 22, 117, true, 250, 47, (.lucas 3 [(2, 2, .two), (7, 1, .small), (2311, 1, .small)])), (5, 4, 119, false, 208, 7, (.lucas 3 [(2, 4, .two), (2707, 1, .small)])), (6, 6, 119, true, 20, 1, .small), (7, 35, 114, true, 215, 66, (.lucas 2 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (281, 1, .small)])), (8, 32, 115, true, 18, 5, .small), (3, 84, 85, false, 1, 1, .two), (7, 82, 87, false, 122, 115, (.lucas 2 [(2, 2, .two), (7027, 1, .small)])), (5, 80, 89, false, 10, 9, .small), (7, 79, 90, false, 221, 194, (.lucas 2 [(2, 2, .two), (13, 1, .small), (1663, 1, .small)])), (5, 40, 113, false, 48, 17, .small), (3, 58, 105, true, 172, 95, (.lucas 3 [(2, 4, .two), (19, 1, .small), (127, 1, .small)])), (9, 1, 120, true, 1681, 14, (.lucas 2 [(2, 2, .two), (7, 1, .small), (100927, 1, (.lucas 3 [(2, 1, .two), (3, 4, .small), (7, 1, .small), (89, 1, .small)]))])), (3, 46, 111, true, 70, 29, .small), (3, 7, 120, true, 823, 48, (.lucas 5 [(2, 4, .two), (3, 1, .small), (14159, 1, .small)])), (7, 75, 94, false, 5, 4, .small), (11, 67, 100, true, 3, 2, .small), (1, 42, 113, true, 600, 223, (.lucas 14 [(2, 7, .two), (3, 1, .small), (11, 1, .small), (97, 1, .small)])), (3, 61, 104, true, 133, 78, .small), (2, 25, 118, true, 85, 18, .small), (1, 66, 101, true, 176, 115, (.lucas 6 [(2, 3, .two), (5, 2, .small), (13, 1, .small), (17, 1, .small)])), (8, 20, 119, true, 6, 1, .small), (7, 72, 97, true, 128, 95, .small), (2, 85, 86, false, 1, 1, .two), (1, 65, 102, true, 725, 462, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 2, .small), (509, 1, .small)])), (5, 83, 88, false, 53, 50, .small)]),
  (25, 15149, [(1, 27, 118, true, 35, 8, .small), (3, 4, 121, true, 454, 15, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (19, 1, .small), (181, 1, .small)])), (11, 38, 115, true, 112, 37, .small), (1, 32, 117, true, 128, 35, .small), (5, 59, 106, true, 115, 64, .small), (1, 24, 119, true, 124, 25, .small), (3, 10, 121, false, 496, 41, (.lucas 3 [(2, 4, .two), (113, 1, .small), (137, 1, .small)])), (11, 47, 112, true, 143, 60, .small), (4, 54, 109, false, 2, 1, .small), (2, 58, 107, false, 404, 219, (.lucas 13 [(2, 3, .two), (3, 2, .small), (7, 1, .small), (419, 1, .small)])), (12, 50, 111, true, 464, 209, (.lucas 3 [(2, 5, .two), (8093, 1, .small)])), (7, 62, 105, false, 22, 13, .small), (8, 16, 121, true, 416, 55, (.lucas 3 [(2, 4, .two), (5, 1, .small), (31, 1, .small), (71, 1, .small)])), (7, 23, 120, true, 407, 78, (.lucas 2 [(2, 2, .two), (3, 1, .small), (11, 1, .small), (1301, 1, .small)])), (3, 61, 106, false, 1199, 690, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 2, .small), (6379, 1, .small)])), (11, 85, 88, false, 323, 312, (.lucas 10 [(2, 3, .two), (3, 2, .small), (2801, 1, .small)])), (1, 33, 118, false, 379, 106, (.lucas 2 [(2, 2, .two), (31, 1, .small), (1249, 1, .small)])), (9, 56, 109, false, 72, 37, .small), (2, 13, 122, false, 75, 8, .small), (3, 30, 119, true, 4, 1, .small), (1, 48, 113, false, 40, 17, .small), (6, 79, 94, true, 307, 258, (.lucas 2 [(2, 2, .two), (3, 3, .small), (1489, 1, .small)])), (5, 70, 101, true, 114, 79, .small), (4, 64, 105, false, 566, 345, (.lucas 2 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (2441, 1, .small)])), (3, 41, 116, true, 713, 252, (.lucas 5 [(2, 5, .two), (3, 1, .small), (7, 1, .small), (23, 1, .small), (37, 1, .small)]))]),
  (25, 15601, [(3, 35, 118, true, 263, 78, (.lucas 2 [(2, 2, .two), (3, 1, .small), (6271, 1, .small)])), (3, 44, 115, false, 196, 75, (.lucas 11 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (367, 1, .small)])), (5, 17, 122, false, 287, 40, (.lucas 3 [(2, 11, .two), (41, 1, .small)])), (6, 8, 123, true, 200, 13, (.lucas 3 [(2, 3, .two), (5021, 1, .small)])), (4, 24, 121, true, 2052, 407, (.lucas 5 [(2, 5, .two), (3, 1, .small), (45587, 1, (.lucas 2 [(2, 1, .two), (23, 1, .small), (991, 1, .small)]))])), (2, 68, 103, false, 568, 375, (.lucas 7 [(2, 4, .two), (3, 2, .small), (3217, 1, .small)])), (7, 29, 120, true, 149, 36, .small), (2, 50, 113, true, 278, 123, (.lucas 2 [(2, 2, .two), (3, 2, .small), (17, 1, .small), (151, 1, .small)])), (3, 74, 99, true, 194, 145, (.lucas 2 [(2, 2, .two), (5, 1, .small), (7, 1, .small), (419, 1, .small)])), (6, 40, 117, false, 38, 13, .small), (4, 87, 88, false, 1, 1, .two), (5, 73, 100, false, 263, 192, (.lucas 5 [(2, 4, .two), (3, 1, .small), (47, 2, .small)])), (3, 57, 110, true, 633, 328, (.lucas 5 [(2, 4, .two), (3, 1, .small), (10589, 1, .small)])), (3, 31, 120, true, 271, 70, (.lucas 2 [(2, 2, .two), (5, 1, .small), (3917, 1, .small)])), (1, 82, 93, false, 482, 425, (.lucas 2 [(2, 2, .two), (103237, 1, (.lucas 5 [(2, 2, .two), (3, 1, .small), (7, 1, .small), (1229, 1, .small)]))])), (6, 1, 124, true, 993, 8, (.lucas 5 [(2, 10, .two), (3, 2, .small), (107, 1, .small)])), (3, 5, 124, false, 99, 4, .small), (12, 23, 122, false, 53, 10, .small), (3, 65, 106, false, 75, 46, .small), (5, 52, 113, false, 176, 81, (.lucas 13 [(2, 5, .two), (3, 1, .small), (17, 1, .small), (23, 1, .small)])), (1, 78, 97, false, 240, 193, (.lucas 7 [(2, 7, .two), (3, 1, .small), (13, 1, .small), (19, 1, .small)])), (11, 11, 124, false, 1037, 92, (.lucas 3 [(2, 3, .two), (135479, 1, (.lucas 7 [(2, 1, .two), (7, 1, .small), (9677, 1, .small)]))])), (7, 30, 121, false, 4, 1, .small), (3, 55, 112, true, 167, 82, (.lucas 2 [(2, 2, .two), (17, 1, .small), (509, 1, .small)])), (5, 59, 110, true, 179, 96, (.lucas 5 [(2, 3, .two), (3, 3, .small), (191, 1, .small)]))]),
  (25, 16073, [(7, 15, 124, true, 215, 26, (.lucas 11 [(2, 2, .two), (5, 2, .small), (7, 1, .small), (67, 1, .small)])), (3, 2, 125, true, 188, 3, (.lucas 5 [(2, 3, .two), (3, 2, .small), (491, 1, .small)])), (2, 4, 125, true, 344, 11, (.lucas 5 [(2, 3, .two), (13, 1, .small), (17, 1, .small), (67, 1, .small)])), (3, 68, 105, false, 88, 57, .small), (18, 6, 125, true, 396, 19, (.lucas 13 [(2, 3, .two), (3, 2, .small), (37, 1, .small), (59, 1, .small)])), (1, 73, 102, false, 95, 68, .small), (3, 19, 124, false, 13, 2, .small), (3, 82, 95, true, 1118, 965, (.lucas 2 [(2, 2, .two), (29, 1, .small), (18803, 1, .small)])), (3, 40, 119, true, 360, 121, (.lucas 13 [(2, 4, .two), (3, 1, .small), (5, 1, .small), (601, 1, .small)])), (6, 43, 118, true, 11, 4, .small), (3, 34, 121, true, 210, 59, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (13, 1, .small), (61, 1, .small)])), (2, 80, 97, false, 40, 33, .small), (15, 21, 124, false, 59, 10, .small), (1, 1, 126, true, 253, 2, (.lucas 2 [(2, 2, .two), (13, 1, .small), (1231, 1, .small)])), (2, 16, 125, true, 86, 11, .small), (3, 65, 108, true, 113, 68, .small), (3, 5, 126, false, 655, 26, (.lucas 2 [(2, 2, .two), (5, 2, .small), (4297, 1, .small)])), (6, 28, 123, true, 22, 5, .small), (9, 36, 121, false, 84, 25, .small), (7, 33, 122, true, 281, 76, (.lucas 3 [(2, 8, .two), (331, 1, .small)])), (8, 25, 124, true, 129, 26, .small), (6, 87, 92, false, 865, 818, (.lucas 2 [(2, 2, .two), (354337, 1, (.lucas 5 [(2, 5, .two), (3, 1, .small), (3691, 1, .small)]))])), (1, 51, 116, true, 323, 142, (.lucas 2 [(2, 2, .two), (31123, 1, (.lucas 3 [(2, 1, .two), (3, 2, .small), (7, 1, .small), (13, 1, .small), (19, 1, .small)]))])), (2, 85, 94, true, 261, 236, (.lucas 13 [(2, 3, .two), (3, 1, .small), (7, 1, .small), (11, 1, .small), (67, 1, .small)])), (1, 63, 110, true, 667, 382, (.lucas 2 [(2, 2, .two), (147703, 1, (.lucas 5 [(2, 1, .two), (3, 1, .small), (103, 1, .small), (239, 1, .small)]))]))]),
  (25, 16561, [(6, 68, 107, true, 310, 197, (.lucas 2 [(2, 2, .two), (29, 1, .small), (1163, 1, .small)])), (11, 44, 119, true, 760, 281, (.lucas 3 [(2, 4, .two), (5, 1, .small), (29, 1, .small), (283, 1, .small)])), (12, 54, 115, false, 296, 139, (.lucas 3 [(2, 3, .two), (13367, 1, .small)])), (1, 50, 117, false, 358, 153, (.lucas 5 [(2, 2, .two), (3, 1, .small), (17, 1, .small), (743, 1, .small)])), (6, 8, 127, true, 16, 1, .small), (3, 29, 124, false, 171, 40, (.lucas 7 [(2, 3, .two), (3, 1, .small), (5, 1, .small), (257, 1, .small)])), (5, 10, 127, false, 38, 3, .small), (1, 43, 120, false, 173, 62, (.lucas 2 [(2, 2, .two), (8443, 1, .small)])), (5, 37, 122, true, 765, 232, (.lucas 7 [(2, 3, .two), (3, 1, .small), (26627, 1, .small)])), (7, 12, 127, false, 582, 55, (.lucas 2 [(2, 2, .two), (3, 2, .small), (11, 1, .small), (863, 1, .small)])), (8, 26, 125, false, 24, 5, .small), (4, 77, 102, true, 53, 40, .small), (3, 70, 107, false, 402, 263, (.lucas 5 [(2, 2, .two), (3, 1, .small), (19231, 1, .small)])), (2, 56, 115, true, 306, 149, (.lucas 11 [(2, 2, .two), (3, 1, .small), (7, 2, .small), (197, 1, .small)])), (3, 60, 113, false, 258, 137, (.lucas 5 [(2, 2, .two), (3, 1, .small), (13, 1, .small), (547, 1, .small)])), (9, 90, 91, false, 1, 1, .two), (1, 64, 111, false, 248, 143, (.lucas 3 [(2, 5, .two), (13, 1, .small), (197, 1, .small)])), (3, 86, 95, true, 116, 105, .small), (5, 7, 128, true, 183, 10, (.lucas 2 [(2, 2, .two), (3, 3, .small), (311, 1, .small)])), (6, 18, 127, true, 1136, 161, (.lucas 3 [(2, 6, .two), (67, 1, .small), (307, 1, .small)])), (1, 59, 114, false, 85, 44, .small), (3, 55, 116, false, 1025, 486, (.lucas 17 [(2, 2, .two), (3, 3, .small), (5, 1, .small), (2383, 1, .small)])), (9, 83, 98, true, 111, 94, .small), (6, 20, 127, true, 108, 17, .small), (2, 13, 128, false, 59, 6, .small)]),
  (25, 17137, [(3, 81, 100, false, 79, 64, .small), (15, 38, 123, true, 560, 173, (.lucas 3 [(2, 3, .two), (23, 1, .small), (1867, 1, .small)])), (4, 72, 107, false, 52, 35, .small), (2, 32, 125, false, 832, 213, (.lucas 5 [(2, 3, .two), (3, 1, .small), (73, 1, .small), (421, 1, .small)])), (1, 4, 129, false, 290, 9, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (23, 1, .small), (61, 1, .small)])), (3, 50, 119, true, 526, 221, (.lucas 3 [(2, 2, .two), (17, 1, .small), (4787, 1, .small)])), (5, 17, 128, false, 15, 2, .small), (9, 78, 103, true, 1306, 989, (.lucas 2 [(2, 2, .two), (17, 1, .small), (61, 1, .small), (647, 1, .small)])), (3, 40, 123, true, 1270, 413, (.lucas 2 [(2, 2, .two), (43, 1, .small), (10369, 1, .small)])), (22, 10, 129, false, 116, 9, .small), (15, 85, 98, false, 83, 72, .small), (3, 83, 100, true, 147, 122, (.lucas 2 [(2, 2, .two), (3, 1, .small), (3041, 1, .small)])), (5, 1, 130, false, 519, 4, (.lucas 5 [(2, 6, .two), (3, 1, .small), (23, 1, .small), (61, 1, .small)])), (4, 36, 125, false, 934, 269, (.lucas 2 [(2, 2, .two), (103, 1, .small), (2293, 1, .small)])), (11, 59, 116, false, 405, 206, (.lucas 2 [(2, 2, .two), (3, 2, .small), (5, 1, .small), (31, 1, .small), (37, 1, .small)])), (3, 9, 130, true, 289, 20, (.lucas 3 [(2, 4, .two), (5, 1, .small), (1049, 1, .small)])), (7, 73, 108, true, 577, 390, (.lucas 2 [(2, 2, .two), (3, 5, .small), (499, 1, .small)])), (2, 11, 130, true, 71, 6, .small), (1, 30, 127, false, 690, 163, (.lucas 2 [(2, 2, .two), (3, 2, .small), (13963, 1, .small)])), (2, 67, 112, false, 341, 204, (.lucas 7 [(2, 3, .two), (3, 3, .small), (17, 1, .small), (43, 1, .small)])), (3, 20, 129, true, 200, 31, (.lucas 3 [(2, 13, .two), (5, 1, .small)])), (6, 58, 117, false, 2, 1, .small), (4, 54, 119, false, 606, 275, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (11, 2, .small), (61, 1, .small)])), (6, 47, 122, true, 135, 52, .small), (5, 91, 94, true, 31, 30, .small)]),
  (24, 17657, [(13, 89, 96, true, 617, 572, (.lucas 3 [(2, 5, .two), (11, 1, .small), (2011, 1, .small)])), (5, 17, 130, false, 367, 48, (.lucas 5 [(2, 5, .two), (3, 1, .small), (1427, 1, .small)])), (12, 53, 120, false, 403, 178, (.lucas 2 [(2, 2, .two), (48523, 1, (.lucas 3 [(2, 1, .two), (3, 1, .small), (8087, 1, .small)]))])), (9, 84, 101, false, 6, 5, .small), (6, 83, 102, false, 145, 118, (.lucas 2 [(2, 2, .two), (8737, 1, .small)])), (1, 26, 129, false, 124, 25, .small), (3, 64, 115, false, 106, 59, .small), (2, 82, 103, false, 672, 535, (.lucas 13 [(2, 4, .two), (3, 1, .small), (19, 1, .small), (809, 1, .small)])), (9, 21, 130, true, 161, 26, .small), (3, 81, 104, true, 321, 250, (.lucas 6 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (31, 1, .small), (89, 1, .small)])), (1, 42, 125, true, 128, 43, .small), (2, 68, 113, false, 108, 65, .small), (4, 45, 124, false, 11, 4, .small), (8, 16, 131, false, 90, 11, .small), (7, 5, 132, false, 475, 18, (.lucas 2 [(2, 2, .two), (3, 1, .small), (19, 1, .small), (991, 1, .small)])), (3, 79, 106, true, 475, 354, (.lucas 10 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (5849, 1, .small)])), (2, 92, 95, true, 348, 337, (.lucas 15 [(2, 4, .two), (3, 1, .small), (4889, 1, .small)])), (3, 91, 96, true, 211, 200, (.lucas 3 [(2, 3, .two), (5, 1, .small), (2113, 1, .small)])), (15, 90, 97, true, 180, 167, (.lucas 7 [(2, 7, .two), (3, 1, .small), (157, 1, .small)])), (1, 87, 100, true, 23, 20, .small), (2, 38, 127, false, 10, 3, .small), (4, 66, 115, false, 54, 31, .small), (3, 86, 101, false, 330, 281, (.lucas 2 [(2, 2, .two), (3, 1, .small), (5, 1, .small), (31, 1, .small), (101, 1, .small)])), (12, 35, 128, false, 117, 32, .small)])
]

private lemma witnessBlocks_sum : (witnessBlocks.map (fun b => b.1)).sum = 999 := rfl

set_option maxRecDepth 4000 in
private lemma witnessBlocks_ok : checkBlocks 2 5 17657 witnessBlocks = true := rfl

private lemma count_Q_5 : Nat.count Q 5 = 1 := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have h : (Finset.range 5).filter Q = {2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Q]
    constructor
    · rintro ⟨hx, hp, h24⟩
      interval_cases x <;> first | rfl | exact absurd hp (by decide) | omega
    · rintro rfl
      exact ⟨by omega, Nat.prime_two, Or.inl rfl⟩
  rw [h, Finset.card_singleton]

theorem solve : OMA.R_oeis_a244290_R1.H1 := by
  intro n hn1 hn2
  exact checkBlocks_sound witnessBlocks 2 999 5 17657
    (by omega) (by omega) (by omega) (by decide) count_Q_5
    witnessBlocks_sum witnessBlocks_ok n (by omega) (by omega)

end A244290H1

theorem OMA.solution : OMA.R_oeis_a244290_R1.H1 := A244290H1.solve
