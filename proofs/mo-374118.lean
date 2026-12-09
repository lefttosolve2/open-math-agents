import OMAStatements.S_mo_374118

namespace OMA.P_mo_374118

open OMA.S_mo_374118

/-! ### Part 1: Constructive CRT and Gödel's β-function coding (zero `omega` / `Classical.choice`) -/

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private lemma fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private lemma dvd_fact : ∀ {k n : Nat}, 1 ≤ k → k ≤ n → k ∣ fact n
  | _, 0, hk1, hk0 => absurd (Nat.le_trans hk1 hk0) (Nat.not_succ_le_zero 0)
  | k, n + 1, hk1, hkn => by
    cases Nat.eq_or_lt_of_le hkn with
    | inl heq =>
      rw [heq]
      exact ⟨fact n, rfl⟩
    | inr hlt =>
      have hle : k ≤ n := Nat.le_of_lt_succ hlt
      rcases dvd_fact hk1 hle with ⟨q, hq⟩
      exact ⟨(n + 1) * q, by
        change (n + 1) * fact n = k * ((n + 1) * q)
        rw [hq, ← Nat.mul_assoc, Nat.mul_comm (n + 1) k, Nat.mul_assoc]⟩

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private lemma le_listMax : ∀ (l : List Nat) (i : Nat) (hi : i < l.length), l[i] ≤ listMax l
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _ => Nat.le_max_left x (listMax xs)
  | x :: xs, i + 1, hi =>
    Nat.le_trans (le_listMax xs i (Nat.lt_of_succ_lt_succ hi)) (Nat.le_max_right x (listMax xs))

private lemma exists_mul_mod_eq_one :
    ∀ k : Nat, ∀ m : Nat, Nat.gcd m k = 1 → ∃ u : Nat, (m * u) % k = 1 % k := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih m hgcd
  cases k with
  | zero =>
    rw [Nat.gcd_zero_right] at hgcd
    exact ⟨1, by rw [hgcd]⟩
  | succ k' =>
    cases k' with
    | zero =>
      exact ⟨0, by rw [Nat.mul_zero]⟩
    | succ k'' =>
      let K := k'' + 2
      have hK_ge2 : 2 ≤ K := Nat.le_add_left 2 k''
      have hK_pos : 0 < K := Nat.lt_of_lt_of_le (by decide) hK_ge2
      let r := m % K
      have hr_lt : r < K := Nat.mod_lt m hK_pos
      have hgcd_rk : Nat.gcd r K = 1 := by
        change Nat.gcd (m % K) K = 1
        rw [← Nat.gcd_rec K m, Nat.gcd_comm K m]
        exact hgcd
      cases hr : r with
      | zero =>
        rw [hr, Nat.gcd_zero_left] at hgcd_rk
        have h21 : 2 ≤ 1 := by rw [← hgcd_rk]; exact hK_ge2
        exact absurd h21 (by decide)
      | succ r' =>
        cases r' with
        | zero =>
          refine ⟨1, ?_⟩
          rw [Nat.mul_one]
          have h1mod : 1 % K = 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hK_ge2)
          rw [h1mod]
          exact hr
        | succ r'' =>
          have hr_ge2 : 2 ≤ r := by rw [hr]; exact Nat.le_add_left 2 r''
          have hr_pos : 0 < r := Nat.lt_of_lt_of_le (by decide) hr_ge2
          have hgcd_kr : Nat.gcd K r = 1 := by rw [Nat.gcd_comm]; exact hgcd_rk
          rcases ih r hr_lt K hgcd_kr with ⟨v, hv⟩
          have h1modr : 1 % r = 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hr_ge2)
          rw [h1modr] at hv
          let t := (K * v) / r
          have hrt : r * t + 1 = K * v := by
            have hdm := Nat.div_add_mod (K * v) r
            rw [hv] at hdm
            exact hdm
          have hv_pos : 1 ≤ v := by
            cases v with
            | zero =>
              rw [Nat.mul_zero] at hrt
              exact absurd hrt (Nat.succ_ne_zero _)
            | succ v' => exact Nat.succ_le_succ (Nat.zero_le v')
          have hKm1_v : 1 ≤ (K - 1) * v :=
            Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hK_ge2)) hv_pos
          have hrt_mul : (K - 1) * (r * t) + K = (K - 1) * (K * v) + 1 := by
            have h1 : (K - 1) * (r * t + 1) = (K - 1) * (K * v) := congrArg ((K - 1) * ·) hrt
            rw [Nat.mul_add, Nat.mul_one] at h1
            have h2 := congrArg (· + 1) h1
            have hK1 : (K - 1) + 1 = K := Nat.sub_add_cancel (Nat.le_trans (by decide) hK_ge2)
            rw [Nat.add_assoc, hK1] at h2
            exact h2
          let q := (K - 1) * v - 1
          have hqK : K * q + K = (K - 1) * (K * v) := by
            have h1 : q + 1 = (K - 1) * v := Nat.sub_add_cancel hKm1_v
            calc
              K * q + K = K * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = K * ((K - 1) * v) := by rw [h1]
              _ = (K - 1) * (K * v) := by
                rw [← Nat.mul_assoc, Nat.mul_comm K (K - 1), Nat.mul_assoc]
          have hrt_eq : (K - 1) * (r * t) = K * q + 1 := by
            have h1 : (K - 1) * (r * t) + K = (K * q + 1) + K := by
              rw [hrt_mul, ← hqK]
              rw [Nat.add_assoc, Nat.add_comm K 1, ← Nat.add_assoc]
            exact Nat.add_right_cancel h1
          refine ⟨(K - 1) * t, ?_⟩
          have hm_decomp : m = K * (m / K) + r := (Nat.div_add_mod m K).symm
          have hprod : m * ((K - 1) * t) = K * ((m / K) * ((K - 1) * t) + q) + 1 := by
            calc
              m * ((K - 1) * t) = (K * (m / K) + r) * ((K - 1) * t) := by rw [← hm_decomp]
              _ = K * (m / K) * ((K - 1) * t) + r * ((K - 1) * t) := Nat.add_mul _ _ _
              _ = K * ((m / K) * ((K - 1) * t)) + (K - 1) * (r * t) := by
                rw [Nat.mul_assoc K (m / K), ← Nat.mul_assoc r (K - 1) t,
                    Nat.mul_comm r (K - 1), Nat.mul_assoc (K - 1) r t]
              _ = K * ((m / K) * ((K - 1) * t)) + (K * q + 1) := by rw [hrt_eq]
              _ = K * ((m / K) * ((K - 1) * t) + q) + 1 := by
                rw [← Nat.add_assoc, ← Nat.mul_add]
          rw [hprod, Nat.mul_add_mod]

private lemma crt_two (m k a b : Nat) (hk : 0 < k) (hcop : Nat.gcd m k = 1)
    (ha : a < m) (hb : b < k) :
    ∃ x : Nat, x % m = a ∧ x % k = b := by
  match Nat.decEq k 1 with
  | isTrue hk1 =>
    rw [hk1] at hb ⊢
    have hb0 : b = 0 := Nat.lt_one_iff.mp hb
    exact ⟨a, Nat.mod_eq_of_lt ha, by rw [hb0, Nat.mod_one]⟩
  | isFalse hk1 =>
    have hk_ge2 : 2 ≤ k := by
      cases k with
      | zero => exact absurd rfl (Nat.ne_of_gt hk)
      | succ k' =>
        cases k' with
        | zero => exact absurd rfl hk1
        | succ k'' => exact Nat.le_add_left 2 k''
    rcases exists_mul_mod_eq_one k m hcop with ⟨u, hu⟩
    have h1mod : 1 % k = 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hk_ge2)
    rw [h1mod] at hu
    have ha_le : a ≤ b + k * a := by
      have h1 : a ≤ k * a := by
        calc
          a = 1 * a := (Nat.one_mul a).symm
          _ ≤ k * a := Nat.mul_le_mul_right a hk
      exact Nat.le_trans h1 (Nat.le_add_left (k * a) b)
    let d := b + k * a - a
    let w := (u * d) % k
    let x := a + m * w
    refine ⟨x, ?_, ?_⟩
    · change (a + m * w) % m = a
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · change (a + m * ((u * d) % k)) % k = b
      have h1 : (m * ((u * d) % k)) % k = d % k := by
        calc
          (m * ((u * d) % k)) % k = (m * (u * d)) % k := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((m * u) * d) % k := by rw [Nat.mul_assoc]
          _ = (((m * u) % k) * (d % k)) % k := Nat.mul_mod (m * u) d k
          _ = (1 * (d % k)) % k := by rw [hu]
          _ = d % k := by rw [Nat.one_mul, Nat.mod_mod]
      calc
        (a + m * ((u * d) % k)) % k = (a % k + (m * ((u * d) % k)) % k) % k := Nat.add_mod _ _ _
        _ = (a % k + d % k) % k := by rw [h1]
        _ = (a + d) % k := (Nat.add_mod a d k).symm
        _ = (b + k * a) % k := by rw [Nat.add_comm a d, Nat.sub_add_cancel ha_le]
        _ = b % k := Nat.add_mul_mod_self_left b k a
        _ = b := Nat.mod_eq_of_lt hb

private lemma coprime_mul_right {g a b : Nat} (ha : Nat.gcd g a = 1) (hb : Nat.gcd g b = 1) :
    Nat.gcd g (a * b) = 1 :=
  Nat.Coprime.mul_right ha hb

private lemma gcd_prod_eq_one (k : Nat) :
    ∀ ms : List Nat, (∀ m ∈ ms, Nat.gcd m k = 1) →
      Nat.gcd (ms.foldl (· * ·) 1) k = 1 := by
  intro ms hms
  have haux : ∀ (acc : Nat) (l : List Nat),
      Nat.gcd acc k = 1 → (∀ m ∈ l, Nat.gcd m k = 1) →
      Nat.gcd (l.foldl (· * ·) acc) k = 1 := by
    intro acc l
    induction l generalizing acc with
    | nil => intro hacc _; exact hacc
    | cons m rest ih =>
      intro hacc hmem
      apply ih (acc * m)
      · rw [Nat.gcd_comm]
        exact coprime_mul_right (by rw [Nat.gcd_comm]; exact hacc)
          (by rw [Nat.gcd_comm]; exact hmem m (List.mem_cons_self ..))
      · intro x hx
        exact hmem x (List.mem_cons_of_mem m hx)
  exact haux 1 ms (Nat.gcd_one_left k) hms

private lemma mod_of_mod_mul_dvd (x P m : Nat) (hdvd : m ∣ P) : (x % P) % m = x % m := by
  rcases hdvd with ⟨q, hq⟩
  have hdm := Nat.div_add_mod x P
  have h : x % m = (x % P) % m := by
    calc
      x % m = (P * (x / P) + x % P) % m := by rw [hdm]
      _ = (m * (q * (x / P)) + x % P) % m := by rw [hq, Nat.mul_assoc]
      _ = (x % P) % m := Nat.mul_add_mod m (q * (x / P)) (x % P)
  exact h.symm

private lemma crt_list :
    ∀ (ps : List (Nat × Nat)),
      (∀ p ∈ ps, 0 < p.1 ∧ p.2 < p.1) →
      ps.Pairwise (fun p q => Nat.gcd p.1 q.1 = 1) →
      ∃ c : Nat, ∀ p ∈ ps, c % p.1 = p.2 := by
  intro ps
  induction ps with
  | nil => intro _ _; exact ⟨0, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    intro hbounds hpw
    have hhd : 0 < hd.1 ∧ hd.2 < hd.1 := hbounds hd (List.mem_cons_self ..)
    have htl_bounds : ∀ p ∈ tl, 0 < p.1 ∧ p.2 < p.1 :=
      fun p hp => hbounds p (List.mem_cons_of_mem hd hp)
    cases hpw with
    | cons hhd_cop htl_pw =>
      rcases ih htl_bounds htl_pw with ⟨c₀, hc₀⟩
      let P := (tl.map Prod.fst).foldl (· * ·) 1
      have hP_pos : 0 < P := by
        have haux : ∀ (acc : Nat) (l : List Nat), 0 < acc → (∀ m ∈ l, 0 < m) →
            0 < l.foldl (· * ·) acc := by
          intro acc l
          induction l generalizing acc with
          | nil => intro h _; exact h
          | cons m r ih2 =>
            intro h hm
            exact ih2 (acc * m) (Nat.mul_pos h (hm m (List.mem_cons_self ..)))
              (fun x hx => hm x (List.mem_cons_of_mem m hx))
        exact haux 1 (tl.map Prod.fst) Nat.zero_lt_one (fun m hm => by
          rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
          exact (htl_bounds p hp).1)
      have hcop : Nat.gcd P hd.1 = 1 :=
        gcd_prod_eq_one hd.1 (tl.map Prod.fst) (fun m hm => by
          rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
          rw [Nat.gcd_comm]
          exact hhd_cop p hp)
      rcases crt_two P hd.1 (c₀ % P) hd.2 hhd.1 hcop (Nat.mod_lt c₀ hP_pos) hhd.2 with ⟨c, hcP, hchd⟩
      refine ⟨c, ?_⟩
      intro p hp
      cases hp with
      | head => exact hchd
      | tail _ hptl =>
        have hdvd : p.1 ∣ P := by
          have haux : ∀ (acc : Nat) (l : List Nat) (m : Nat),
              (m ∣ acc ∨ m ∈ l) → m ∣ l.foldl (· * ·) acc := by
            intro acc l
            induction l generalizing acc with
            | nil =>
              intro m hm
              cases hm with
              | inl hd => exact hd
              | inr hn => exact nomatch hn
            | cons x r ih2 =>
              intro m hm
              apply ih2 (acc * x) m
              cases hm with
              | inl hd => exact Or.inl (Nat.dvd_trans hd (Nat.dvd_mul_right acc x))
              | inr hmem =>
                cases hmem with
                | head => exact Or.inl (Nat.dvd_mul_left x acc)
                | tail _ hr => exact Or.inr hr
          exact haux 1 (tl.map Prod.fst) p.1 (Or.inr (List.mem_map.mpr ⟨p, hptl, rfl⟩))
        have h1 : c % p.1 = (c % P) % p.1 := (mod_of_mod_mul_dvd c P p.1 hdvd).symm
        have h2 : (c₀ % P) % p.1 = c₀ % p.1 := mod_of_mod_mul_dvd c₀ P p.1 hdvd
        rw [h1, hcP, h2]
        exact hc₀ p hptl

private lemma beta_moduli_coprime (M i j : Nat) (hij : i < j) (hj : j < M) :
    Nat.gcd (1 + (i + 1) * fact M) (1 + (j + 1) * fact M) = 1 := by
  let d := fact M
  let mi := 1 + (i + 1) * d
  let mj := 1 + (j + 1) * d
  let g := Nat.gcd mi mj
  have hg_mi : g ∣ mi := Nat.gcd_dvd_left mi mj
  have hg_mj : g ∣ mj := Nat.gcd_dvd_right mi mj
  have hdiff_eq : mi + (j - i) * d = mj := by
    change 1 + (i + 1) * d + (j - i) * d = 1 + (j + 1) * d
    rw [Nat.add_assoc, ← Nat.add_mul]
    have hji : (i + 1) + (j - i) = j + 1 := by
      rw [Nat.add_comm i 1, Nat.add_assoc, Nat.add_comm i (j - i),
          Nat.sub_add_cancel (Nat.le_of_lt hij), Nat.add_comm 1 j]
    rw [hji]
  have hg_diff : g ∣ (j - i) * d := by
    have h := (Nat.dvd_add_right hg_mi).mp (by rw [hdiff_eq]; exact hg_mj)
    exact h
  have hg_cop_d : Nat.gcd g d = 1 := by
    let e := Nat.gcd g d
    have he_g : e ∣ g := Nat.gcd_dvd_left g d
    have he_d : e ∣ d := Nat.gcd_dvd_right g d
    have he_mi : e ∣ mi := Nat.dvd_trans he_g hg_mi
    have he_id : e ∣ (i + 1) * d := Nat.dvd_trans he_d (Nat.dvd_mul_left d (i + 1))
    have he_1 : e ∣ 1 := (Nat.dvd_add_left he_id).mp he_mi
    exact Nat.dvd_one.mp he_1
  have hji_pos : 1 ≤ j - i := Nat.sub_pos_of_lt hij
  have hji_le : j - i ≤ M := Nat.le_trans (Nat.sub_le j i) (Nat.le_of_lt hj)
  have hji_dvd_d : (j - i) ∣ d := dvd_fact hji_pos hji_le
  have hg_cop_ji : Nat.gcd g (j - i) = 1 := by
    let e := Nat.gcd g (j - i)
    have he_g : e ∣ g := Nat.gcd_dvd_left g (j - i)
    have he_ji : e ∣ (j - i) := Nat.gcd_dvd_right g (j - i)
    have he_d : e ∣ d := Nat.dvd_trans he_ji hji_dvd_d
    have he_gd : e ∣ Nat.gcd g d := Nat.dvd_gcd he_g he_d
    rw [hg_cop_d] at he_gd
    exact Nat.dvd_one.mp he_gd
  have hg_cop_prod : Nat.gcd g ((j - i) * d) = 1 := coprime_mul_right hg_cop_ji hg_cop_d
  have hg_dvd_1 : g ∣ 1 := by
    rw [← hg_cop_prod]
    exact Nat.dvd_gcd (Nat.dvd_refl g) hg_diff
  exact Nat.dvd_one.mp hg_dvd_1

private lemma beta_encode_list (l : List Nat) :
    ∃ c d : Nat, ∀ (i : Nat) (hi : i < l.length), godelBeta c d i = l[i] := by
  let M := max l.length (listMax l) + 1
  let d := fact M
  have hM_le_d : M ≤ d := by
    have hle : ∀ n : Nat, n ≤ fact n := by
      intro n
      cases n with
      | zero => exact Nat.zero_le _
      | succ m =>
        exact Nat.le_of_dvd (fact_pos (m + 1)) (dvd_fact (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_refl _))
    exact hle M
  let ps : List (Nat × Nat) :=
    (List.range l.length).attach.map fun ⟨i, hi⟩ =>
      (1 + (i + 1) * d, l[i]'(List.mem_range.mp hi))
  have hbounds : ∀ p ∈ ps, 0 < p.1 ∧ p.2 < p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨i, hi⟩, _, rfl⟩
    have hi_lt : i < l.length := List.mem_range.mp hi
    refine ⟨Nat.add_pos_left Nat.zero_lt_one _, ?_⟩
    have hli : l[i] < M :=
      Nat.lt_succ_of_le (Nat.le_trans (le_listMax l i hi_lt) (Nat.le_max_right _ _))
    have hd_le : d ≤ (i + 1) * d := by
      calc
        d = 1 * d := (Nat.one_mul d).symm
        _ ≤ (i + 1) * d := Nat.mul_le_mul_right d (Nat.succ_pos i)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hli hM_le_d)
      (Nat.le_trans hd_le (Nat.le_add_left _ 1))
  have hpw : ps.Pairwise (fun p q => Nat.gcd p.1 q.1 = 1) := by
    have hrange : (List.range l.length).Pairwise (· < ·) := List.pairwise_lt_range
    have hattach : (List.range l.length).attach.Pairwise (fun a b => a.1 < b.1) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have h1 := (List.pairwise_iff_getElem.mp hrange) a b
        (by simpa using ha) (by simpa using hb) hab
      simpa using h1
    refine List.Pairwise.map _ (fun {a b} hab => ?_) hattach
    have hb_lt : b.1 < l.length := List.mem_range.mp b.2
    have hb_M : b.1 < M :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hb_lt) (Nat.le_max_left _ _))
    exact beta_moduli_coprime M a.1 b.1 hab hb_M
  rcases crt_list ps hbounds hpw with ⟨c, hc⟩
  refine ⟨c, d, ?_⟩
  intro i hi
  have hmem : (1 + (i + 1) * d, l[i]) ∈ ps := by
    refine List.mem_map.mpr ⟨⟨i, List.mem_range.mpr hi⟩, List.mem_attach _ _, rfl⟩
  exact hc _ hmem

private lemma beta_extend (c d n v : Nat) :
    ∃ c' d' : Nat,
      (∀ i : Nat, i ≤ n → godelBeta c' d' i = godelBeta c d i) ∧
      godelBeta c' d' (n + 1) = v := by
  let l : List Nat := (List.range (n + 1)).map (godelBeta c d) ++ [v]
  have hlen : l.length = n + 2 := by
    simp [l]
  rcases beta_encode_list l with ⟨c', d', hc'⟩
  refine ⟨c', d', ?_, ?_⟩
  · intro i hi
    have hi1 : i < n + 1 := Nat.lt_succ_of_le hi
    have hi2 : i < l.length := by rw [hlen]; exact Nat.lt_trans hi1 (Nat.lt_succ_self _)
    have h := hc' i hi2
    have hget : l[i]'hi2 = godelBeta c d i := by
      have hlen1 : ((List.range (n + 1)).map (godelBeta c d)).length = n + 1 := by simp
      have h1 : l[i]'hi2 = ((List.range (n + 1)).map (godelBeta c d))[i]'(by rw [hlen1]; exact hi1) :=
        List.getElem_append_left (by rw [hlen1]; exact hi1)
      rw [h1]
      simp
    exact h.trans hget
  · have hn1 : n + 1 < l.length := by rw [hlen]; exact Nat.lt_succ_self (n + 1)
    have h := hc' (n + 1) hn1
    have hget : l[n + 1]'hn1 = v := by
      have hlen1 : ((List.range (n + 1)).map (godelBeta c d)).length = n + 1 := by simp
      have h1 : l[n + 1]'hn1 = [v][n + 1 - ((List.range (n + 1)).map (godelBeta c d)).length]'(by
          rw [hlen1, Nat.sub_self]; exact Nat.zero_lt_one) :=
        List.getElem_append_right (by rw [hlen1]; exact Nat.le_refl _)
      rw [h1]
      simp [hlen1]
    exact h.trans hget

/-! ### Part 2 & Part 3(a–c): General Primitive Recursion & Exponentiation via β-coding -/

private lemma primRecRel_base (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x z : Nat) :
    PrimRecRel g h x 0 z ↔ z = g x := by
  constructor
  · rintro ⟨c, d, h0, _, hz⟩
    exact hz.symm.trans h0
  · intro hz
    rw [hz]
    refine ⟨g x, g x + 1, ?_, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    · change g x % (1 + 1 * (g x + 1)) = g x
      rw [Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.le_add_left (g x) 1))
    · change g x % (1 + 1 * (g x + 1)) = g x
      rw [Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.le_add_left (g x) 1))

private lemma primRecRel_step (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x y w : Nat) :
    PrimRecRel g h x (y + 1) w ↔ ∃ z : Nat, PrimRecRel g h x y z ∧ w = h x y z := by
  constructor
  · rintro ⟨c, d, h0, hstep, hw⟩
    refine ⟨godelBeta c d y, ⟨c, d, h0, fun i hi => hstep i (Nat.lt_succ_of_lt hi), rfl⟩, ?_⟩
    exact hw.symm.trans (hstep y (Nat.lt_succ_self y))
  · rintro ⟨z, ⟨c, d, h0, hstep, hz⟩, rfl⟩
    rcases beta_extend c d y (h x y z) with ⟨c', d', heq, hnew⟩
    refine ⟨c', d', ?_, ?_, hnew⟩
    · rw [heq 0 (Nat.zero_le y)]; exact h0
    · intro i hi
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl heqi =>
        rw [heqi, heq y (Nat.le_refl y), hz, hnew]
      | inr hlti =>
        rw [heq (i + 1) (Nat.succ_le_of_lt hlti), heq i (Nat.le_of_lt hlti)]
        exact hstep i hlti

private lemma primRecRel_func (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x y : Nat) :
    (∃ z : Nat, PrimRecRel g h x y z) ∧
    (∀ z₁ z₂ : Nat, PrimRecRel g h x y z₁ → PrimRecRel g h x y z₂ → z₁ = z₂) := by
  induction y with
  | zero =>
    refine ⟨⟨g x, (primRecRel_base g h x (g x)).mpr rfl⟩, ?_⟩
    intro z₁ z₂ h1 h2
    rw [(primRecRel_base g h x z₁).mp h1, (primRecRel_base g h x z₂).mp h2]
  | succ y ih =>
    rcases ih with ⟨⟨z, hz⟩, huniq⟩
    refine ⟨⟨h x y z, (primRecRel_step g h x y (h x y z)).mpr ⟨z, hz, rfl⟩⟩, ?_⟩
    intro w₁ w₂ hw1 hw2
    rcases (primRecRel_step g h x y w₁).mp hw1 with ⟨z₁, hz₁, rfl⟩
    rcases (primRecRel_step g h x y w₂).mp hw2 with ⟨z₂, hz₂, rfl⟩
    rw [huniq z₁ z₂ hz₁ hz₂]

private lemma expRel_iff_primRec (x y z : Nat) :
    ExpRel x y z ↔ PrimRecRel (fun _ => 1) (fun a _ acc => acc * a) x y z :=
  Iff.rfl

private lemma expRel_iff_pow (x y z : Nat) : ExpRel x y z ↔ z = x ^ y := by
  induction y generalizing z with
  | zero =>
    exact (primRecRel_base (fun _ => 1) (fun a _ acc => acc * a) x z)
  | succ y ih =>
    rw [expRel_iff_primRec, primRecRel_step]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [(ih u).mp hu]
      rfl
    · intro hz
      refine ⟨x ^ y, (ih (x ^ y)).mpr rfl, hz⟩

private lemma part2 :
    (∀ x y : Nat, (∃ z : Nat, ExpRel x y z) ∧
      (∀ z₁ z₂ : Nat, ExpRel x y z₁ → ExpRel x y z₂ → z₁ = z₂)) ∧
    (∀ x z : Nat, ExpRel x 0 z ↔ z = 1) ∧
    (∀ x y z w : Nat, ExpRel x y z → (ExpRel x (y + 1) w ↔ w = z * x)) ∧
    (∀ x y z : Nat, ExpRel x y z ↔ z = x ^ y) := by
  refine ⟨fun x y => primRecRel_func (fun _ => 1) (fun a _ acc => acc * a) x y,
          fun x z => primRecRel_base (fun _ => 1) (fun a _ acc => acc * a) x z,
          ?_, expRel_iff_pow⟩
  intro x y z w hz
  rw [expRel_iff_pow] at hz ⊢
  rw [hz]
  rfl

/-! ### Part 3(d): Syntactic TMR Translation `ExtFormula → BaseFormula` -/

private def liftBaseTerm (cutoff delta : Nat) : BaseTerm → BaseTerm
  | .var n => if n < cutoff then .var n else .var (n + delta)
  | .zero => .zero
  | .succ t => .succ (liftBaseTerm cutoff delta t)
  | .add t₁ t₂ => .add (liftBaseTerm cutoff delta t₁) (liftBaseTerm cutoff delta t₂)
  | .mul t₁ t₂ => .mul (liftBaseTerm cutoff delta t₁) (liftBaseTerm cutoff delta t₂)

private def liftBaseFormula (cutoff delta : Nat) : BaseFormula → BaseFormula
  | .eq t₁ t₂ => .eq (liftBaseTerm cutoff delta t₁) (liftBaseTerm cutoff delta t₂)
  | .bot => .bot
  | .imp φ ψ => .imp (liftBaseFormula cutoff delta φ) (liftBaseFormula cutoff delta ψ)
  | .all φ => .all (liftBaseFormula (cutoff + 1) delta φ)

private lemma evalBaseTerm_lift_one (v : Nat) :
    ∀ (cutoff : Nat) (ρ : Nat → Nat) (t : BaseTerm),
      evalBaseTerm (fun n => if n < cutoff then ρ n else if n = cutoff then v else ρ (n - 1))
        (liftBaseTerm cutoff 1 t) = evalBaseTerm ρ t := by
  intro cutoff ρ t
  induction t with
  | var n =>
    unfold liftBaseTerm
    match Nat.decLt n cutoff with
    | isTrue h => simp [h, evalBaseTerm]
    | isFalse h =>
      have hgt : ¬ (n + 1 < cutoff) := fun hlt => h (Nat.lt_trans (Nat.lt_succ_self n) hlt)
      have hne : n + 1 ≠ cutoff := fun heq => h (by rw [← heq]; exact Nat.lt_succ_self n)
      simp [h, hgt, hne, evalBaseTerm]
  | zero => rfl
  | succ t ih => simp [liftBaseTerm, evalBaseTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [liftBaseTerm, evalBaseTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [liftBaseTerm, evalBaseTerm, ih₁, ih₂]

private lemma insertEnv_cons (v w : Nat) (cutoff : Nat) (ρ : Nat → Nat) :
    consEnv w (fun n => if n < cutoff then ρ n else if n = cutoff then v else ρ (n - 1)) =
    (fun n => if n < cutoff + 1 then consEnv w ρ n else if n = cutoff + 1 then v else consEnv w ρ (n - 1)) := by
  funext n
  cases n with
  | zero => simp [consEnv]
  | succ m =>
    match Nat.decLt m cutoff with
    | isTrue h =>
      have h1 : m + 1 < cutoff + 1 := Nat.succ_lt_succ h
      simp [consEnv, h, h1]
    | isFalse h =>
      match Nat.decEq m cutoff with
      | isTrue heq =>
        simp [consEnv, heq]
      | isFalse heq =>
        have h1 : ¬ (m + 1 < cutoff + 1) := fun hlt => h (Nat.lt_of_succ_lt_succ hlt)
        cases m with
        | zero =>
          have hc0 : cutoff = 0 := by
            cases cutoff with
            | zero => rfl
            | succ c => exact absurd (Nat.succ_pos c) h
          exact absurd hc0.symm heq
        | succ m' =>
          simp [consEnv, h, heq, h1]

private lemma evalBaseFormula_lift_one (v : Nat) :
    ∀ (φ : BaseFormula) (cutoff : Nat) (ρ : Nat → Nat),
      evalBaseFormula (fun n => if n < cutoff then ρ n else if n = cutoff then v else ρ (n - 1))
        (liftBaseFormula cutoff 1 φ) ↔ evalBaseFormula ρ φ := by
  intro φ
  induction φ with
  | eq t₁ t₂ =>
    intro cutoff ρ
    simp [liftBaseFormula, evalBaseFormula, evalBaseTerm_lift_one]
  | bot =>
    intro _ _
    exact Iff.rfl
  | imp φ ψ ih₁ ih₂ =>
    intro cutoff ρ
    simp only [liftBaseFormula, evalBaseFormula]
    exact ⟨fun h hφ => (ih₂ cutoff ρ).mp (h ((ih₁ cutoff ρ).mpr hφ)),
           fun h hφ => (ih₂ cutoff ρ).mpr (h ((ih₁ cutoff ρ).mp hφ))⟩
  | all φ ih =>
    intro cutoff ρ
    simp only [liftBaseFormula, evalBaseFormula]
    constructor
    · intro h w
      have hw := h w
      rw [insertEnv_cons] at hw
      exact (ih (cutoff + 1) (consEnv w ρ)).mp hw
    · intro h w
      rw [insertEnv_cons]
      exact (ih (cutoff + 1) (consEnv w ρ)).mpr (h w)

private lemma evalBaseFormula_lift0 (v : Nat) (ρ : Nat → Nat) (φ : BaseFormula) :
    evalBaseFormula (consEnv v ρ) (liftBaseFormula 0 1 φ) ↔ evalBaseFormula ρ φ := by
  have heq : consEnv v ρ = (fun n => if n < 0 then ρ n else if n = 0 then v else ρ (n - 1)) := by
    funext n
    cases n <;> rfl
  rw [heq]
  exact evalBaseFormula_lift_one v φ 0 ρ

private lemma evalBaseFormula_lift1 (u v : Nat) (ρ : Nat → Nat) (φ : BaseFormula) :
    evalBaseFormula (consEnv u (consEnv v ρ)) (liftBaseFormula 1 1 φ) ↔
      evalBaseFormula (consEnv u ρ) φ := by
  have heq : consEnv u (consEnv v ρ) =
      (fun n => if n < 1 then consEnv u ρ n else if n = 1 then v else consEnv u ρ (n - 1)) := by
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      cases m <;> rfl
  rw [heq]
  exact evalBaseFormula_lift_one v φ 1 (consEnv u ρ)

/-- `t₁ < t₂` encoded in `BaseFormula` as `¬ ∀ k, t₁ + (k + 1) ≠ t₂`. -/
private def ltFormula (t₁ t₂ : BaseTerm) : BaseFormula :=
  .imp (.all (.imp (.eq (.add (liftBaseTerm 0 1 t₁) (.succ (.var 0))) (liftBaseTerm 0 1 t₂)) .bot)) .bot

private lemma evalBaseFormula_ltFormula (ρ : Nat → Nat) (t₁ t₂ : BaseTerm) :
    evalBaseFormula ρ (ltFormula t₁ t₂) ↔ evalBaseTerm ρ t₁ < evalBaseTerm ρ t₂ := by
  unfold ltFormula
  simp only [evalBaseFormula, evalBaseTerm]
  have hlift : ∀ k t, evalBaseTerm (consEnv k ρ) (liftBaseTerm 0 1 t) = evalBaseTerm ρ t := by
    intro k t
    have heq : consEnv k ρ = (fun n => if n < 0 then ρ n else if n = 0 then k else ρ (n - 1)) := by
      funext n; cases n <;> rfl
    rw [heq]
    exact evalBaseTerm_lift_one k 0 ρ t
  constructor
  · intro h
    match Nat.decLt (evalBaseTerm ρ t₁) (evalBaseTerm ρ t₂) with
    | isTrue hlt => exact hlt
    | isFalse hlt =>
      exfalso
      apply h
      intro k hk
      rw [hlift k t₁, hlift k t₂] at hk
      have hle : evalBaseTerm ρ t₁ + 1 ≤ evalBaseTerm ρ t₂ := by
        rw [← hk]
        exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) _
      exact hlt hle
  · intro hlt hall
    have hk : evalBaseTerm ρ t₁ + ((evalBaseTerm ρ t₂ - evalBaseTerm ρ t₁ - 1) + 1) = evalBaseTerm ρ t₂ := by
      have hpos : 1 ≤ evalBaseTerm ρ t₂ - evalBaseTerm ρ t₁ := Nat.sub_pos_of_lt hlt
      rw [Nat.sub_add_cancel hpos, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    apply hall (evalBaseTerm ρ t₂ - evalBaseTerm ρ t₁ - 1)
    rw [hlift _ t₁, hlift _ t₂]
    exact hk

/-- `godelBeta c d i = r` encoded in `BaseFormula` using only `{0, S, +, *}`. -/
private def betaEqFormula (tc td ti tr : BaseTerm) : BaseFormula :=
  -- ¬ ∀ q, ∀ k, (c = q * (1 + (i + 1) * d) + r → r + (k + 1) = 1 + (i + 1) * d → ⊥)
  let c2 := liftBaseTerm 0 1 (liftBaseTerm 0 1 tc)
  let d2 := liftBaseTerm 0 1 (liftBaseTerm 0 1 td)
  let i2 := liftBaseTerm 0 1 (liftBaseTerm 0 1 ti)
  let r2 := liftBaseTerm 0 1 (liftBaseTerm 0 1 tr)
  let m2 := BaseTerm.add (.succ .zero) (.mul (.succ i2) d2)
  .imp (.all (.all (.imp (.eq c2 (.add (.mul (.var 1) m2) r2))
                         (.imp (.eq (.add r2 (.succ (.var 0))) m2) .bot)))) .bot

private lemma evalBaseTerm_lift0 (v : Nat) (ρ : Nat → Nat) (t : BaseTerm) :
    evalBaseTerm (consEnv v ρ) (liftBaseTerm 0 1 t) = evalBaseTerm ρ t := by
  have heq : consEnv v ρ = (fun n => if n < 0 then ρ n else if n = 0 then v else ρ (n - 1)) := by
    funext n; cases n <;> rfl
  rw [heq]
  exact evalBaseTerm_lift_one v 0 ρ t

private lemma evalBaseFormula_betaEq (ρ : Nat → Nat) (tc td ti tr : BaseTerm) :
    evalBaseFormula ρ (betaEqFormula tc td ti tr) ↔
      godelBeta (evalBaseTerm ρ tc) (evalBaseTerm ρ td) (evalBaseTerm ρ ti) = evalBaseTerm ρ tr := by
  unfold betaEqFormula godelBeta
  simp only [evalBaseFormula, evalBaseTerm, consEnv, evalBaseTerm_lift0]
  let c := evalBaseTerm ρ tc
  let d := evalBaseTerm ρ td
  let i := evalBaseTerm ρ ti
  let r := evalBaseTerm ρ tr
  let m := 1 + (i + 1) * d
  have hm_pos : 0 < m := Nat.add_pos_left Nat.zero_lt_one _
  change ((∀ (q k : Nat), c = q * m + r → r + (k + 1) = m → False) → False) ↔ c % m = r
  constructor
  · intro h
    match Nat.decEq (c % m) r with
    | isTrue heq => exact heq
    | isFalse heq =>
      exfalso
      apply h
      intro q k hcq hrm
      have hr_lt : r < m := by
        rw [← hrm]
        exact Nat.add_lt_add_left (Nat.succ_pos k) r
      have hmod : c % m = r := by
        rw [hcq, Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      exact heq hmod
  · intro heq hall
    have hr_lt : r < m := by rw [← heq]; exact Nat.mod_lt c hm_pos
    have hq : c = (c / m) * m + r := by
      rw [← heq, Nat.mul_comm (c / m) m]
      exact (Nat.div_add_mod c m).symm
    have hk : r + ((m - r - 1) + 1) = m := by
      have hpos : 1 ≤ m - r := Nat.sub_pos_of_lt hr_lt
      rw [Nat.sub_add_cancel hpos, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hr_lt)]
    exact hall (c / m) (m - r - 1) hq hk

/-- `ExpRel tx ty tz` encoded in `BaseFormula` via Gödel's β-function. -/
private def expRelFormula (tx ty tz : BaseTerm) : BaseFormula :=
  -- vars under `∀ c (var 1), ∀ d (var 0)`: lift tx, ty, tz twice
  let x2 := liftBaseTerm 0 1 (liftBaseTerm 0 1 tx)
  let y2 := liftBaseTerm 0 1 (liftBaseTerm 0 1 ty)
  let z2 := liftBaseTerm 0 1 (liftBaseTerm 0 1 tz)
  let h0 := betaEqFormula (.var 1) (.var 0) .zero (.succ .zero)
  -- ∀ i (var 2), ∀ r1 (var 1), ∀ r2 (var 0):
  --   i < y → beta(c, d, i) = r1 → beta(c, d, i+1) = r2 → r2 = r1 * x
  let c5 := BaseTerm.var 4
  let d5 := BaseTerm.var 3
  let x5 := liftBaseTerm 0 1 (liftBaseTerm 0 1 (liftBaseTerm 0 1 x2))
  let y5 := liftBaseTerm 0 1 (liftBaseTerm 0 1 (liftBaseTerm 0 1 y2))
  let hstep :=
    BaseFormula.all (.all (.all
      (.imp (ltFormula (.var 2) y5)
        (.imp (betaEqFormula c5 d5 (.var 2) (.var 1))
          (.imp (betaEqFormula c5 d5 (.succ (.var 2)) (.var 0))
            (.eq (.var 0) (.mul (.var 1) x5)))))))
  let hz := betaEqFormula (.var 1) (.var 0) y2 z2
  .imp (.all (.all (.imp h0 (.imp hstep (.imp hz .bot))))) .bot

private lemma evalBaseFormula_expRel (ρ : Nat → Nat) (tx ty tz : BaseTerm) :
    evalBaseFormula ρ (expRelFormula tx ty tz) ↔
      evalBaseTerm ρ tz = evalBaseTerm ρ tx ^ evalBaseTerm ρ ty := by
  unfold expRelFormula
  simp only [evalBaseFormula, evalBaseFormula_betaEq, evalBaseFormula_ltFormula,
    evalBaseTerm, consEnv, evalBaseTerm_lift0]
  let x := evalBaseTerm ρ tx
  let y := evalBaseTerm ρ ty
  let z := evalBaseTerm ρ tz
  change ((∀ (c d : Nat), godelBeta c d 0 = 1 →
      (∀ (i r₁ r₂ : Nat), i < y → godelBeta c d i = r₁ → godelBeta c d (i + 1) = r₂ → r₂ = r₁ * x) →
      godelBeta c d y = z → False) → False) ↔ z = x ^ y
  constructor
  · intro h
    match Nat.decEq z (x ^ y) with
    | isTrue heq => exact heq
    | isFalse heq =>
      exfalso
      apply h
      intro c d h0 hstep hz
      have hexp : ExpRel x y z := by
        refine ⟨c, d, h0, ?_, hz⟩
        intro i hi
        exact hstep i (godelBeta c d i) (godelBeta c d (i + 1)) hi rfl rfl
      exact heq ((expRel_iff_pow x y z).mp hexp)
  · intro heq hall
    rcases (expRel_iff_pow x y z).mpr heq with ⟨c, d, h0, hstep, hz⟩
    apply hall c d h0 _ hz
    intro i r₁ r₂ hi hr₁ hr₂
    rw [← hr₂, ← hr₁]
    exact hstep i hi

/-- `termDef t` is a `BaseFormula` with free variable `0` standing for the value of `t`. -/
private def termDef : ExtTerm → BaseFormula
  | .var n => .eq (.var 0) (.var (n + 1))
  | .zero => .eq (.var 0) .zero
  | .succ t =>
    .all (.imp (liftBaseFormula 1 1 (termDef t)) (.eq (.var 1) (.succ (.var 0))))
  | .add t₁ t₂ =>
    .all (.imp (liftBaseFormula 1 1 (termDef t₁))
      (.all (.imp (liftBaseFormula 1 1 (liftBaseFormula 1 1 (termDef t₂)))
        (.eq (.var 2) (.add (.var 1) (.var 0))))))
  | .mul t₁ t₂ =>
    .all (.imp (liftBaseFormula 1 1 (termDef t₁))
      (.all (.imp (liftBaseFormula 1 1 (liftBaseFormula 1 1 (termDef t₂)))
        (.eq (.var 2) (.mul (.var 1) (.var 0))))))
  | .exp t₁ t₂ =>
    .all (.imp (liftBaseFormula 1 1 (termDef t₁))
      (.all (.imp (liftBaseFormula 1 1 (liftBaseFormula 1 1 (termDef t₂)))
        (expRelFormula (.var 1) (.var 0) (.var 2)))))

private lemma evalBaseFormula_termDef :
    ∀ (t : ExtTerm) (ρ : Nat → Nat) (v : Nat),
      evalBaseFormula (consEnv v ρ) (termDef t) ↔ v = evalExtTerm ρ t := by
  intro t
  induction t with
  | var n =>
    intro ρ v
    rfl
  | zero =>
    intro ρ v
    rfl
  | succ t ih =>
    intro ρ v
    simp only [termDef, evalBaseFormula, evalBaseFormula_lift1, evalBaseTerm, consEnv, evalExtTerm]
    constructor
    · intro h
      exact h (evalExtTerm ρ t) ((ih ρ (evalExtTerm ρ t)).mpr rfl)
    · intro hv u hu
      rw [hv, (ih ρ u).mp hu]
  | add t₁ t₂ ih₁ ih₂ =>
    intro ρ v
    simp only [termDef, evalBaseFormula, evalBaseFormula_lift1, evalBaseTerm, consEnv, evalExtTerm]
    constructor
    · intro h
      exact h (evalExtTerm ρ t₁) ((ih₁ ρ (evalExtTerm ρ t₁)).mpr rfl)
              (evalExtTerm ρ t₂) ((ih₂ ρ (evalExtTerm ρ t₂)).mpr rfl)
    · intro hv u₁ hu₁ u₂ hu₂
      rw [hv, (ih₁ ρ u₁).mp hu₁, (ih₂ ρ u₂).mp hu₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    intro ρ v
    simp only [termDef, evalBaseFormula, evalBaseFormula_lift1, evalBaseTerm, consEnv, evalExtTerm]
    constructor
    · intro h
      exact h (evalExtTerm ρ t₁) ((ih₁ ρ (evalExtTerm ρ t₁)).mpr rfl)
              (evalExtTerm ρ t₂) ((ih₂ ρ (evalExtTerm ρ t₂)).mpr rfl)
    · intro hv u₁ hu₁ u₂ hu₂
      rw [hv, (ih₁ ρ u₁).mp hu₁, (ih₂ ρ u₂).mp hu₂]
  | exp t₁ t₂ ih₁ ih₂ =>
    intro ρ v
    simp only [termDef, evalBaseFormula, evalBaseFormula_lift1, evalBaseFormula_expRel,
      evalBaseTerm, consEnv, evalExtTerm]
    constructor
    · intro h
      exact h (evalExtTerm ρ t₁) ((ih₁ ρ (evalExtTerm ρ t₁)).mpr rfl)
              (evalExtTerm ρ t₂) ((ih₂ ρ (evalExtTerm ρ t₂)).mpr rfl)
    · intro hv u₁ hu₁ u₂ hu₂
      rw [hv, (ih₁ ρ u₁).mp hu₁, (ih₂ ρ u₂).mp hu₂]

/-- Tarski–Mostowski–Robinson syntactic translation eliminating `exp` into PA. -/
private def tmrTranslate : ExtFormula → BaseFormula
  | .eq t₁ t₂ =>
    .all (.imp (termDef t₁)
      (.all (.imp (liftBaseFormula 1 1 (termDef t₂)) (.eq (.var 1) (.var 0)))))
  | .bot => .bot
  | .imp φ ψ => .imp (tmrTranslate φ) (tmrTranslate ψ)
  | .all φ => .all (tmrTranslate φ)

private lemma tmrTranslate_sound :
    ∀ (φ : ExtFormula) (ρ : Nat → Nat),
      evalExtFormula ρ φ ↔ evalBaseFormula ρ (tmrTranslate φ) := by
  intro φ
  induction φ with
  | eq t₁ t₂ =>
    intro ρ
    simp only [tmrTranslate, evalExtFormula, evalBaseFormula,
      evalBaseFormula_lift1, evalBaseFormula_termDef, evalBaseTerm, consEnv]
    constructor
    · intro heq u₁ hu₁ u₂ hu₂
      rw [hu₁, hu₂, heq]
    · intro h
      exact h (evalExtTerm ρ t₁) rfl (evalExtTerm ρ t₂) rfl
  | bot =>
    intro _
    exact Iff.rfl
  | imp φ ψ ih₁ ih₂ =>
    intro ρ
    simp only [tmrTranslate, evalExtFormula, evalBaseFormula]
    exact ⟨fun h hφ => (ih₂ ρ).mp (h ((ih₁ ρ).mpr hφ)),
           fun h hφ => (ih₂ ρ).mpr (h ((ih₁ ρ).mp hφ))⟩
  | all φ ih =>
    intro ρ
    simp only [tmrTranslate, evalExtFormula, evalBaseFormula]
    exact ⟨fun h v => (ih (consEnv v ρ)).mp (h v),
           fun h v => (ih (consEnv v ρ)).mpr (h v)⟩

private lemma part3 :
    (∀ (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x y : Nat),
      (∃ z : Nat, PrimRecRel g h x y z) ∧
      (∀ z₁ z₂ : Nat, PrimRecRel g h x y z₁ → PrimRecRel g h x y z₂ → z₁ = z₂)) ∧
    (∀ (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x z : Nat),
      PrimRecRel g h x 0 z ↔ z = g x) ∧
    (∀ (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x y w : Nat),
      PrimRecRel g h x (y + 1) w ↔ ∃ z : Nat, PrimRecRel g h x y z ∧ w = h x y z) ∧
    (∃ tr : ExtFormula → BaseFormula,
      (∀ (ρ : Nat → Nat) (φ : ExtFormula),
        evalExtFormula ρ φ ↔ evalBaseFormula ρ (tr φ)) ∧
      (∀ ρ : Nat → Nat, evalBaseFormula ρ (tr expBaseAxiom)) ∧
      (∀ ρ : Nat → Nat, evalBaseFormula ρ (tr expStepAxiom))) := by
  refine ⟨primRecRel_func, primRecRel_base, primRecRel_step, tmrTranslate,
          fun ρ φ => tmrTranslate_sound φ ρ, ?_, ?_⟩
  · intro ρ
    exact (tmrTranslate_sound expBaseAxiom ρ).mp (fun _ => rfl)
  · intro ρ
    exact (tmrTranslate_sound expStepAxiom ρ).mp (fun _ _ => rfl)

/-! ### Part 4: Non-degenerate negative witnesses -/

private lemma part4 :
    (∀ x y z : Nat, y ≤ 1 → (BadExpRel x y z ↔ z = x ^ y)) ∧
    (¬ ∃ w : Nat, BadExpRel 2 2 w) ∧
    (∀ x : Nat, NonFuncRel x 0 1) ∧
    (∃ z₁ z₂ : Nat, NonFuncRel 0 0 z₁ ∧ NonFuncRel 0 0 z₂ ∧ z₁ ≠ z₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hy
    cases y with
    | zero =>
      unfold BadExpRel
      constructor
      · rintro (⟨_, hz⟩ | ⟨h01, _⟩)
        · exact hz
        · exact absurd h01 (by decide)
      · intro hz
        exact Or.inl ⟨rfl, hz⟩
    | succ y' =>
      cases y' with
      | zero =>
        unfold BadExpRel
        constructor
        · rintro (⟨h10, _⟩ | ⟨_, hz⟩)
          · exact absurd h10 (by decide)
          · rw [hz, Nat.pow_one]
        · intro hz
          rw [Nat.pow_one] at hz
          exact Or.inr ⟨rfl, hz⟩
      | succ y'' =>
        exact absurd (Nat.le_of_succ_le_succ hy) (Nat.not_succ_le_zero y'')
  · rintro ⟨w, ⟨h20, _⟩ | ⟨h21, _⟩⟩
    · exact absurd h20 (by decide)
    · exact absurd h21 (by decide)
  · intro _
    exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨1, 2, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩, by decide⟩

end OMA.P_mo_374118

theorem OMA.solution : type_of% @OMA.S_mo_374118.main :=
  ⟨⟨OMA.P_mo_374118.beta_encode_list, OMA.P_mo_374118.beta_extend⟩,
   OMA.P_mo_374118.part2,
   OMA.P_mo_374118.part3,
   OMA.P_mo_374118.part4⟩
