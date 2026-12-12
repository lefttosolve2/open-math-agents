import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2_H1_R1

/-!
# Missing 607 or 3967

We follow the split of @benjorgensen02-glitch and the path estimates of
@adammcarter. Primes below 477 are fixed by the abundance inequality. On a path
starting at a prime at least 19, a cofactor below 940 can therefore have odd
part only 1, 31 or 223. This gives the finite table used below. The path from
8191 needs a separate estimate, before summing the remaining Mersenne tail.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace MissingPair

private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def base : Finset ℕ := {3,5,7,19,31,223}

private lemma gap {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (pos : 0 < p)
    (out : p ∉ base) (sub : base ⊆ P) (small : (∏ q ∈ P, A q) < 2) :
    477 ≤ p ∧ (607 ∈ P → p ≠ 607 → 2200 ≤ p) := by
  have mono : ∀ T : Finset ℕ, T ⊆ P → p ∉ T → A p * ∏ q ∈ T, A q < 2 := by
    intro T hT hout
    rw [← prod_insert hout]
    refine lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le (insert_subset hp hT) ?_ ?_) small
    · intro q _; unfold A; positivity
    · intro q _ _; unfold A; exact le_add_of_nonneg_right (by positivity)
  have comp : ∀ k : ℕ, p ≤ k → A k ≤ A p := by
    intro k h
    unfold A
    gcongr
  have val : (∏ q ∈ base, A q) = 262144 / 131347 := by
    norm_num [base,A,Finset.prod_insert]
  constructor
  · by_contra! h
    have e := mono base sub out
    rw [val] at e
    exact (not_le.mpr e) (le_trans (by norm_num [A] : (2:ℚ) ≤ A 476 * (262144 / 131347))
      (mul_le_mul_of_nonneg_right (comp 476 (by omega)) (by norm_num)))
  · intro h607 ne
    by_contra! h
    have e := mono (insert 607 base) (insert_subset h607 sub) (by simp [ne,out])
    rw [prod_insert (by decide : 607 ∉ base),val] at e
    exact (not_le.mpr e) (le_trans (by norm_num [A] : (2:ℚ) ≤ A 2199 * (A 607 * (262144 / 131347)))
      (mul_le_mul_of_nonneg_right (comp 2199 (by omega)) (by norm_num [A])))

private def nodes : List ℕ := [19,31,223,607,991,1783,7927,8191,16381]
private def cutoff (c : ℕ) : ℕ :=
  if c = 19 then 17800 else if c = 31 then 29000 else if c = 223 then 99000 else
  if c = 607 then 19423 else if c = 991 then 16000 else if c = 8191 then 32763 else
  if c = 16381 then 250000 else 150000
private def extra (c : ℕ) : List ℕ :=
  if c = 19 then [607] else if c = 31 then [991,3967] else if c = 223 then [1783] else
  if c = 607 then [1213] else if c = 991 then [7927] else if c = 8191 then [16381] else []

private lemma candidates {c d i p : ℕ} (hc : c ∈ nodes) (hd : d ∈ [1,31,223])
    (hdc : d = 1 ∨ c < d) (hi : i ∈ List.range 10) (e : p+1 = c*d*2^i)
    (hp : p.Prime) (odd : p ≠ 2) (lo : 477 ≤ p) : p ∈ extra c ∨ cutoff c ≤ p := by
  have cert : ∀ a ∈ nodes, ∀ b ∈ ([1,31,223] : List ℕ), ∀ j ∈ List.range 10,
      b = 1 ∨ a < b → 0 < j →
      let q := a*b*2^j - 1
      477 ≤ q → q ∈ extra a ∨ cutoff a ≤ q ∨
        ∃ u ∈ ([3,5,7,11,17,37,59,71,83,181] : List ℕ), 1 < u ∧ u < q ∧ u ∣ q := by
    decide +kernel
  have hpos : 0 < i := by
    by_contra! hi0
    have ic : i = 0 := by omega
    have z : ∀ a ∈ nodes, ∀ b ∈ ([1,31,223] : List ℕ), ¬ 2 ∣ a*b := by decide
    apply z c hc d hd
    rw [ic,pow_zero,mul_one] at e
    rw [← e]
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two odd
    omega
  have h := cert c hc d hd i hi hdc hpos
  dsimp only at h
  rw [← e,Nat.add_sub_cancel] at h
  rcases h lo with h|h|⟨u,_,hu,lt,dvd⟩
  · exact .inl h
  · exact .inr h
  · exact False.elim ((hp.eq_one_or_self_of_dvd u dvd).elim (ne_of_gt hu) (ne_of_lt lt))

private lemma classify {p c : ℕ} (hc : c ∈ nodes) (hp : p.Prime) (odd : p ≠ 2)
    (lo : 477 ≤ p) (dv : c ∣ p+1) (ns : ¬ c^2 ∣ p+1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r < 477 → c ≤ r ∧ r ∈ base) :
    p ∈ extra c ∨ cutoff c ≤ p := by
  obtain ⟨k,eq⟩ := dv
  have cp := (by decide : ∀ a ∈ nodes, 19 ≤ a ∧ ¬ 2 ∣ a ∧ cutoff a ≤ a*940) c hc
  by_cases big : 940 ≤ k
  · right
    have le := (Nat.mul_le_mul_left c big)
    have b : cutoff c < c*940 := (by decide : ∀ a ∈ nodes, cutoff a < a*940) c hc
    omega
  have even : 2 ∣ k := by
    have : 2 ∣ c*k := by rw [← eq]; obtain ⟨j,hj⟩ := hp.odd_of_ne_two odd; omega
    exact (Nat.prime_two.dvd_mul.mp this).resolve_left cp.2.1
  have nz : k ≠ 0 := by intro h; rw [h,mul_zero] at eq; omega
  have form : ∃ d ∈ ([1,31,223] : List ℕ), (d = 1 ∨ c < d) ∧ ∃ i, k = d*2^i := by
    by_cases h : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ k
    · obtain ⟨r,pr,ne,rd⟩ := h
      have aux : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ k → (s = 31 ∨ s = 223) ∧ c < s := by
        intro s ps ns2 sd
        have b : 2*s ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
          (((Nat.coprime_primes Nat.prime_two ps).mpr (Ne.symm ns2)).mul_dvd_of_dvd_of_dvd even sd)
        have sc : s ≠ c := by
          rintro rfl
          exact ns (by rw [eq,pow_two]; exact Nat.mul_dvd_mul_left _ sd)
        obtain ⟨cs,sm⟩ := least s ps ns2 (by rw [eq]; exact dvd_mul_of_dvd_right sd c) (by omega)
        have cl := cp.1
        clear * - cs sm cl sc
        simp only [base,mem_insert,mem_singleton] at sm
        omega
      obtain ⟨rr,cr⟩ := aux r pr ne rd
      have mi : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ k → r ≤ s := by
        intro s ps ns2 sd
        have ss := (aux s ps ns2 sd).1
        by_contra! lt
        have sr : Nat.Coprime r s := (Nat.coprime_primes pr ps).mpr (ne_of_gt lt)
        have rs := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (sr.mul_dvd_of_dvd_of_dvd rd sd)
        have sl : 31 ≤ s := by clear * - ss; omega
        exact big (le_trans (by decide : 940 ≤ 31 * 31) ((Nat.mul_le_mul (sl.trans lt.le) sl).trans rs))
      rcases child_cases nz even pr ne rd mi with f|b
      · exact ⟨r,by simp [rr],.inr cr,f⟩
      · have rl : 31 ≤ r := by clear * - rr; omega
        exact False.elim (big (le_trans (by decide : 940 ≤ 2*31*31)
          ((Nat.mul_le_mul (Nat.mul_le_mul_left _ rl) rl).trans b)))
    · have eq1 : k / 2 ^ k.factorization 2 = 1 := by
        by_contra not1
        have d := Nat.minFac_dvd (k / 2 ^ k.factorization 2)
        have n2 := Nat.not_dvd_ordCompl Nat.prime_two nz
        exact h ⟨_,Nat.minFac_prime not1,fun e => n2 (by rw [e] at d; exact d),
          d.trans (Nat.ordCompl_dvd k 2)⟩
      have proj := Nat.ordProj_mul_ordCompl_eq_self k 2
      rw [eq1,mul_one] at proj
      exact ⟨1,by simp,.inl rfl,k.factorization 2,by rw [one_mul]; exact proj.symm⟩
  obtain ⟨d,hd,dc,i,ki⟩ := form
  have hi : i < 10 := by
    by_contra! le
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have : 2^i ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (by rw [ki]; exact dvd_mul_left _ _)
    omega
  exact candidates hc hd dc (List.mem_range.mpr hi) (by rw [eq,ki,mul_assoc]) hp odd lo

-- Each entry includes the factor A at the node itself. The flag records 607 ∈ P.
private def β (t : Bool) (p : ℕ) : ℚ :=
  if p = 3 then (if t then 1687158895 else 1684399775) / 1000000000 else
  if p = 5 then (if t then 1265369171 else 1263299831) / 1000000000 else
  if p = 7 then (if t then 1148005255 else 1148641228) / 1000000000 else
  if p = 19 then (if t then 1054474309 else 1052749859) / 1000000000 else
  if p = 31 then (if t then 1032329258 else 1033443830) / 1000000000 else
  if p = 223 then (if t then 1004504598 else 1005061074) / 1000000000 else
  if p = 607 then 1001750593 / 1000000000 else
  if p = 991 then 1001148710 / 1000000000 else
  if p = 1783 then 1000574194 / 1000000000 else
  if p = 7927 then 1000139487 / 1000000000 else
  if p = 8191 then 1000191141 / 1000000000 else
  if p = 16381 then 1000069047 / 1000000000 else B p

private lemma normal {p : ℕ} (t : Bool) (out : p ∉ 3 :: 5 :: 7 :: nodes) : β t p = B p := by
  simp only [nodes,List.mem_cons,List.not_mem_nil,or_false,not_or] at out
  simp [β,out]

private lemma bounds {p : ℕ} (t : Bool) (hp : 2 ≤ p) : A p ≤ β t p ∧ β t p ≤ B p := by
  by_cases h : p ∈ 3 :: 5 :: 7 :: nodes
  · exact (by decide +kernel : ∀ u : Bool, ∀ q ∈ 3 :: 5 :: 7 :: nodes,
      A q ≤ β u q ∧ β u q ≤ B q) t p h
  · rw [normal t h]
    exact ⟨one_add_le_B hp,le_rfl⟩

private lemma transitions (t : Bool) (c : ℕ) (hc : c ∈ nodes) :
    A c * B (cutoff c) ≤ β t c ∧
    ∀ p ∈ extra c, (p = 607 → t = true) → (c = 607 → t = true) →
      (t = true → p = 607 ∨ 2200 ≤ p) → (t = true → p ≠ 3967) → A c * β t p ≤ β t c := by
  exact (by decide +kernel : ∀ u : Bool, ∀ a ∈ nodes,
    A a * B (cutoff a) ≤ β u a ∧
    ∀ q ∈ extra a, (q = 607 → u = true) → (a = 607 → u = true) →
      (u = true → q = 607 ∨ 2200 ≤ q) → (u = true → q ≠ 3967) → A a * β u q ≤ β u a) t c hc

private lemma step {P S : Finset ℕ} (t : Bool) (flag : t = true ↔ 607 ∈ P)
    (missing : ¬ (607 ∈ P ∧ 3967 ∈ P)) (sub : base ⊆ P) (small : (∏ q ∈ P, A q) < 2)
    (simple : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ S)
    (closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ P ∨ r ∈ S)
    (square : ∀ p ∈ P, ∀ c ∈ P, ¬ c^2 ∣ p+1)
    (unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (high : ∀ r ∈ S, 477 ≤ r)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (dv : c ∣ p+1)
    (mi : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → c ≤ r) : A c * β t p ≤ β t c := by
  obtain ⟨pp,p2,_⟩ := simple p hp
  obtain ⟨pc,c2,_⟩ := simple c hc
  by_cases h : c ∈ 3 :: 5 :: 7 :: nodes
  · simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · have e := unique p hp 5 (sub (by decide)) 3 hc dv (by decide)
      rw [e]; cases t <;> norm_num [A,β]
    · have e := unique p hp 19 (sub (by decide)) 5 hc dv (by decide)
      rw [e]; cases t <;> norm_num [A,β]
    · have e := unique p hp 223 (sub (by decide)) 7 hc dv (by decide)
      rw [e]; cases t <;> norm_num [A,β]
    have out : p ∉ base := fun b => (by decide : ∀ a ∈ nodes, ∀ q ∈ base, ¬ a ∣ q+1) c h p b dv
    have gp := gap hp pp.pos out sub small
    have cl := classify h pp p2 gp.1 dv (square p hp c hc) (by
      intro r pr r2 rd rl
      have ns : r ∉ S := fun x => (not_le.mpr rl) (high r x)
      have mem := (closed p hp r pr r2 rd).resolve_right ns
      exact ⟨mi r pr r2 ns rd,Classical.byContradiction fun z =>
        (not_le.mpr rl) (gap mem pr.pos z sub small).1⟩)
    obtain ⟨far,near⟩ := transitions t c h
    rcases cl with close|lower
    · exact near p close (fun e => flag.mpr (e ▸ hp)) (fun e => flag.mpr (e ▸ hc))
        (fun x => or_iff_not_imp_left.mpr (gp.2 (flag.mp x)))
        (fun x e => missing ⟨flag.mp x,e ▸ hp⟩)
    · have ge := (by decide : ∀ a ∈ nodes, 2 ≤ cutoff a) c h
      exact (mul_le_mul_of_nonneg_left ((bounds t pp.two_le).2.trans (B_anti ge lower))
        (by unfold A; positivity)).trans far
  · rw [normal t h]
    exact (mul_le_mul_of_nonneg_left (bounds t pp.two_le).2 (by unfold A; positivity)).trans
      (B_step pc.two_le (two_mul_le pc c2 pp p2 dv))

private def heads : Finset ℕ := {3,7,31,8191}
private def cap (t : Bool) : ℚ := (∏ q ∈ heads, β t q) * (131072/131068)

private lemma large {p : ℕ} (t : Bool) (hp : p.Prime) : 1 ≤ β t p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1 / (p:ℚ))).trans (bounds t hp.two_le).1

private lemma mersenne {Q : Finset ℕ} (t : Bool) (pr : ∀ q ∈ Q, q.Prime)
    (pow : ∀ q ∈ Q, ∃ k : ℕ, q+1 = 2^k) (no : 127 ∉ Q) :
    (∏ q ∈ Q, β t q) ≤ cap t := by
  have sub : Q.filter (fun q => q < 131071) ⊆ heads := by
    intro p h
    obtain ⟨hp,lt⟩ := mem_filter.mp h
    obtain ⟨k,e⟩ := pow p hp
    have pp := pr p hp
    simp only [heads,mem_insert,mem_singleton]
    by_cases b : p < 8191
    · have ne : p ≠ 127 := fun f => no (f ▸ hp)
      have := mersenne_small pp e b
      omega
    have k1 : 13 ≤ k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 12 by omega)
      omega
    have k2 : k ≤ 16 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 17 ≤ k by omega)
      omega
    interval_cases k
    · omega
    · have : p = 16383 := by omega
      rw [this] at pp; norm_num at pp
    · have : p = 32767 := by omega
      rw [this] at pp; norm_num at pp
    · have : p = 65535 := by omega
      rw [this] at pp; norm_num at pp
  have pos : ∀ p ∈ Q, 0 ≤ β t p := fun p hp => zero_le_one.trans (large t (pr p hp))
  have ph : ∀ p ∈ heads, 1 ≤ β t p := by
    intro p hp
    exact large t (by
      simp only [heads,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> norm_num)
  unfold cap
  rw [← prod_filter_mul_prod_filter_not Q (fun q => q < 131071) (β t)]
  refine mul_le_mul (prod_le_prod_of_subset_of_one_le sub
    (fun p h => pos p (mem_filter.mp h).1) (fun p h _ => ph p h)) ?_
    (prod_nonneg (fun p h => pos p (mem_filter.mp h).1))
    (prod_nonneg (fun p h => zero_le_one.trans (ph p h)))
  refine (prod_le_prod (g := B) (fun p h => pos p (mem_filter.mp h).1)
    (fun p h => (bounds t (pr p (mem_filter.mp h).1).two_le).2)).trans ?_
  refine (tail_bound _ _ 131071 rfl (by decide)
    (fun p h => le_of_not_gt (mem_filter.mp h).2) ?_).trans (by norm_num)
  intro p hp q hq lt
  obtain ⟨i,ei⟩ := pow p (mem_filter.mp hp).1
  obtain ⟨j,ej⟩ := pow q (mem_filter.mp hq).1
  have ij : i < j := by
    by_contra! b
    have := Nat.pow_le_pow_right (by decide : 0 < 2) b
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from ij)
  rw [pow_succ] at this
  omega

private lemma leaves {S L : Finset ℕ} (t : Bool) (pr : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (smooth : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ S)
    (sprime : ∀ z ∈ S, z.Prime ∧ S.card + 3 ≤ z) (no : 127 ∉ L) :
    (∏ q ∈ L, β t q) ≤ cap t * ∏ z ∈ S, (z:ℚ) / (z - 2 - (S.card:ℚ)) := by
  let f : ℕ → Prop := fun p => (p+1) / 2 ^ (p+1).factorization 2 = 1
  let _ : DecidablePred f := fun p => inferInstanceAs (Decidable ((p+1) / 2 ^ (p+1).factorization 2 = 1))
  have pos : ∀ p ∈ L, 0 ≤ β t p := fun p hp => zero_le_one.trans (large t (pr p hp).1)
  have top : (∏ q ∈ L.filter f, β t q) ≤ cap t := by
    refine mersenne t (fun q h => (pr q (mem_filter.mp h).1).1) ?_
      (fun h => no (mem_filter.mp h).1)
    intro p h
    have a := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    have b : (p+1) / 2 ^ (p+1).factorization 2 = 1 := (mem_filter.mp h).2
    rw [b,mul_one] at a
    exact ⟨_,a.symm⟩
  rw [← prod_filter_mul_prod_filter_not L f (β t)]
  refine mul_le_mul top ?_ (prod_nonneg (fun q h => pos q (mem_filter.mp h).1))
    ((prod_nonneg (fun q h => pos q (mem_filter.mp h).1)).trans top)
  refine (prod_le_prod (g := B) (fun q h => pos q (mem_filter.mp h).1)
    (fun q h => (bounds t (pr q (mem_filter.mp h).1).1.two_le).2)).trans ?_
  apply nleaf_bound sprime
  intro q h
  obtain ⟨mem,ne⟩ := mem_filter.mp h
  obtain ⟨pq,n2⟩ := pr q mem
  obtain ⟨j,e⟩ := pq.odd_of_ne_two n2
  exact ⟨by omega,ne,smooth q mem⟩

private lemma finish {S : Finset ℕ} (t : Bool)
    (pair : S={274177,67280421310721} ∨ S={137089,67280421310721}) :
    (1+1/(2:ℚ)^64)*(∏ z ∈ S,(1+1/(z:ℚ)^4))*
      (cap t * ∏ z ∈ S, (z:ℚ) / (z - 2 - (S.card:ℚ))) < 2 := by
  rcases pair with rfl|rfl <;> cases t <;> norm_num [cap,heads,β,prod_insert]

private lemma combine (S P : Finset ℕ) (pair : S={274177,67280421310721} ∨ S={137089,67280421310721})
    (ps : ∀ z ∈ S, z.Prime) (simple : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ S)
    (sub : base ⊆ P)
    (closed : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ P ∨ c ∈ S)
    (square : ∀ p ∈ P, ∀ c ∈ P, ¬ c^2 ∣ p+1)
    (unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (small : (∏ p ∈ P, A p) < 2) (missing : ¬ (607 ∈ P ∧ 3967 ∈ P)) :
    (1+1/(2:ℚ)^64)*(∏ z ∈ S,(1+1/(z:ℚ)^4))*(∏ p ∈ P,A p) < 2 := by
  let t := decide (607 ∈ P)
  have flag : t = true ↔ 607 ∈ P := decide_eq_true_iff
  obtain ⟨g,hg⟩ := exists_child S
  have high : ∀ z ∈ S, 477 ≤ z := by rcases pair with rfl|rfl <;> decide
  have card : S.card = 2 := by rcases pair with rfl|rfl <;> decide
  have cut : (∏ p ∈ P,A p) ≤ ∏ p ∈ P.filter (fun q => g q ∉ P), β t p := by
    refine path_bound g (β t) _ _ rfl (fun p hp => (simple p hp).1.pos) ?_ ?_
      (fun p hp => (bounds t (simple p hp).1.two_le).1) ?_
    · intro p hp hc
      have a := simple (g p) hc
      have b := simple p hp
      have c := two_mul_le a.1 a.2.1 b.1 b.2.1 (hg p).1
      have d := a.1.two_le
      omega
    · intro p hp q hq hc eq
      exact unique p hp q hq _ hc (hg p).1 (by rw [eq]; exact (hg q).1)
    · intro p hp hc
      exact step t flag missing sub small simple closed square unique high hp hc (hg p).1 (hg p).2.2.2
  have key : (∏ p ∈ P,A p) ≤ cap t * ∏ z ∈ S, (z:ℚ) / (z - 2 - (S.card:ℚ)) := by
    refine cut.trans (leaves t ?_ ?_ ?_ ?_)
    · intro q hq
      have pp := simple q (mem_filter.mp hq).1
      exact ⟨pp.1,pp.2.1⟩
    · intro q hq
      obtain ⟨mem,out⟩ := mem_filter.mp hq
      apply (hg q).2.1
      by_contra ne
      obtain ⟨pr,n2,ns⟩ := (hg q).2.2.1 ne
      exact out ((closed q mem _ pr n2 (hg q).1).resolve_right ns)
    · intro z hz
      exact ⟨ps z hz,by rw [card]; exact le_trans (by decide : 2+3 ≤ 477) (high z hz)⟩
    · intro h
      have mem := (mem_filter.mp h).1
      exact (by decide : ¬ 477 ≤ 127) (gap mem (by decide) (by decide) sub small).1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left key ?_) (finish t pair)
  exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => by positivity))

end MissingPair

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2.TenthArithmetic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2_H1_R1.H1 := by
  intro S P pair simple sub _ _ closed square unique small missing
  refine MissingPair.combine S P pair ?_ simple sub closed square unique small missing
  intro z hz
  rcases pair with rfl|rfl <;> simp only [mem_insert,mem_singleton] at hz <;>
    rcases hz with rfl|rfl <;> first | exact prime_67280421310721 | norm_num
