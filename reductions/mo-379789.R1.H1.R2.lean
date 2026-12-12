import OMAReductions.R_mo_379789_R1

/-!
# A lower bound on the exponents in the finite gap of MO 379789

The factor 47 - 1 forces either a multiple of 23 at 47 or a multiple
of 11 elsewhere, by the parent reduction.  Here we rule out every such
exponent vector in the entire box [1,128]^n at once.

Each row (p,k,c,a) forbids exponents divisible by k at p. For such an
exponent e, the factor p^e-1 has a divisor c between a^2 and (a+1)^2
which is coprime both to its cofactor and to every other possible factor.
Hence the product cannot be square. The last four rows use the exclusions
of earlier rows. No primality or factorization of c is required.

The remaining task is recast as a square ratio at a largest exponent.
Both directions are proved. In particular, the cutoff does not remove
any possible solution. The split is at the entry of 89, the second
factor of 2^11-1 = 23 * 89, into the list of bases.
-/

namespace OMA.R_mo_379789_R1_H1_R2

private structure Row where
  p : ℕ
  k : ℕ
  c : ℕ
  a : ℕ

private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private def seeds : List Row :=
  [⟨5, 11, 12207031, 3493⟩,
   ⟨7, 11, 293459, 541⟩,
   ⟨11, 11, 28531167061, 168911⟩,
   ⟨17, 11, 2141993519227, 1463555⟩,
   ⟨19, 11, 6471681049901, 2543949⟩,
   ⟨23, 11, 3937230404603, 1984245⟩,
   ⟨29, 11, 18944890940537, 4352572⟩,
   ⟨31, 11, 150332843, 12261⟩,
   ⟨37, 11, 1855860368209, 1362299⟩,
   ⟨41, 11, 598183730126357, 24457794⟩,
   ⟨43, 11, 22126041415981493, 148748248⟩,
   ⟨47, 11, 53742591632261137, 231824484⟩,
   ⟨53, 11, 178250690949465223, 422197454⟩,
   ⟨59, 11, 805243954219, 897353⟩,
   ⟨61, 11, 4242586390571, 2059753⟩,
   ⟨67, 11, 1890149702927663, 43475851⟩,
   ⟨71, 11, 143554218709131407, 378885495⟩,
   ⟨73, 11, 189448481623405621, 435256799⟩,
   ⟨79, 11, 1750258119644519, 41836086⟩,
   ⟨83, 11, 15705261201683973613, 3962986399⟩,
   ⟨89, 11, 42789766155282323, 206856873⟩,
   ⟨97, 11, 837197335075000483, 914984882⟩,
   ⟨101, 11, 4850731942023115457, 2202437727⟩,
   ⟨103, 11, 681955794031158527, 825806147⟩,
   ⟨107, 11, 1170978015274541, 34219556⟩,
   ⟨109, 11, 238928370861611831951, 15457308008⟩,
   ⟨113, 11, 555085255645420259, 745040438⟩,
   ⟨127, 11, 47834644354838156839, 6916259419⟩,
   ⟨131, 11, 1897570593469, 1377523⟩,
   ⟨47, 23, 271497018603086569701895095256712759, 521053757882127330⟩,
   ⟨37, 8, 10529, 102⟩,
   ⟨101, 8, 584609, 764⟩,
   ⟨71, 35, 1449166211667748919915478334460073228893676404447, 1203813196333944878854758⟩,
   ⟨83, 70, 9139750406959612756647101142762782319748270210535658709223961222632364423699984652909001041842052859167516073317, 95602041855598527570129286060898523537630589474981378115⟩,
   ⟨41, 82, 704090152734649427423293201085200624500222176774767458066398812513410003409951484419299990383772172245364491831501187947947, 26534697147973055911044846779897210705682895575765846586938172⟩,
   ⟨103, 67, 3532497091058927235969070863055841378221977119770715348146496422661376135475294796039402419393916676306846455697643219295556675163, 59434813796788555565044585768493105621819832273539353270351526427⟩]

private def extra : List Row :=
  [⟨13, 11, 18041, 134⟩,
   ⟨53, 10, 2011, 44⟩,
   ⟨3, 11, 3851, 62⟩,
   ⟨2, 11, 89, 9⟩]



private def separates (r : Row) (D : List Row) (p e : ℕ) : Prop :=
  let m := p^e - 1
  if p = r.p then r.k ∣ e → r.c ∣ m ∧ r.c.Coprime (m / r.c)
  else r.c.Coprime m ∨ ∃ d ∈ D, d.p = p ∧ d.k ∣ e

private instance (r : Row) (D : List Row) (p e : ℕ) : Decidable (separates r D p e) := by
  unfold separates
  dsimp only
  split <;> infer_instance

private def valid (D : List Row) (r : Row) : Prop :=
  r.a^2 < r.c ∧ r.c < (r.a+1)^2 ∧
  ∀ p ∈ primes, ∀ e ∈ List.range' 1 128, separates r D p e

private instance (D : List Row) (r : Row) : Decidable (valid D r) := by
  unfold valid
  infer_instance

private def verified (D : List Row) : List Row → Prop
  | [] => True
  | r :: rs => valid D r ∧ verified (r :: D) rs

private def others (p : ℕ) := ((seeds.filter (fun r => r.p != p)).map Row.c).prod

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem independent : ∀ p ∈ primes, ∀ e ∈ List.range' 1 128,
    (others p).Coprime (p^e - 1) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem attached : ∀ r ∈ seeds, r.a^2 < r.c ∧ r.c < (r.a+1)^2 ∧
    ∀ e ∈ List.range' 1 128, separates r [] r.p e := by
  decide +kernel

private theorem initial : ∀ r ∈ seeds, valid [] r := by
  intro r hr
  obtain ⟨lo,hi,check⟩ := attached r hr
  refine ⟨lo,hi,?_⟩
  intro p hp e he
  by_cases h : p = r.p
  · subst p
    exact check e he
  · have hmem : r.c ∈ (seeds.filter (fun t => t.p != p)).map Row.c :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr, by simpa using Ne.symm h⟩,rfl⟩
    have hc := Nat.coprime_list_prod_left_iff.mp (independent p hp e he) r.c hmem
    simp only [separates, if_neg h]
    exact .inl hc

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem rest : verified seeds extra := by
  simp only [extra, verified]
  decide +kernel

private def avoids (D : List Row) (p e : ℕ) : Prop :=
  ∀ d ∈ D, d.p = p → ¬ d.k ∣ e

private lemma false_square (r : Row) (D : List Row) (hv : valid D r)
    (m z y : ℕ) (hdiv : r.c ∣ m) (hco : r.c.Coprime (m / r.c))
    (hrest : r.c.Coprime z) (hy : m * z = y ^ 2) : False := by
  have ha : r.c * (m / r.c * z) = y ^ 2 := by
    rw [← mul_assoc, Nat.mul_div_cancel' hdiv, hy]
  have hu : IsUnit (gcd r.c (m / r.c * z)) := by
    change IsUnit (Nat.gcd r.c (m / r.c * z))
    rw [(hco.mul_right hrest).gcd_eq_one]
    exact isUnit_one
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow hu ha
  rcases le_or_gt w r.a with h | h
  · exact (not_lt_of_ge (hw.symm ▸ Nat.pow_le_pow_left h 2 : r.c ≤ r.a^2)) hv.1
  · exact (not_lt_of_ge (hw.symm ▸ Nat.pow_le_pow_left h 2 : (r.a+1)^2 ≤ r.c)) hv.2.1

private theorem exclude {n : ℕ} (x : Fin n → ℕ) {y : ℕ}
    (hp : ∀ j, Nat.nth Nat.Prime (j : Fin n).val ∈ primes)
    (hx : ∀ j, x j ∈ List.range' 1 128)
    (hy : (∏ j, (Nat.nth Nat.Prime j.val ^ x j - 1)) = y^2)
    (D : List Row) (hd : ∀ j, avoids D (Nat.nth Nat.Prime (j : Fin n).val) (x j))
    (r : Row) (hv : valid D r) (i : Fin n) (hi : r.p = Nat.nth Nat.Prime i.val) :
    ¬ r.k ∣ x i := by
  intro h
  let f := fun j : Fin n => Nat.nth Nat.Prime j.val ^ x j - 1
  have hit := hv.2.2 _ (hp i) _ (hx i)
  unfold separates at hit
  rw [if_pos hi.symm] at hit
  refine false_square r D hv (f i) (∏ j ∈ Finset.univ.erase i, f j) y
    (hit h).1 (hit h).2 ?_ ?_
  · apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    have hne : Nat.nth Nat.Prime j.val ≠ r.p := by
      rw [hi]
      exact fun e => (Finset.mem_erase.mp hj).1
        (Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e))
    have sep := hv.2.2 _ (hp j) _ (hx j)
    unfold separates at sep
    rw [if_neg hne] at sep
    rcases sep with h | ⟨d,hm,he,hk⟩
    · exact h
    · exact (hd j d hm he hk).elim
  · exact (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).trans hy

private lemma access (i : ℕ) (h : i < 32) : Nat.nth Nat.Prime i ∈ primes := by
  rw [OMA.R_mo_379789_R1.prime_at _ (by omega)]
  interval_cases i <;> decide

private theorem coverage (p : ℕ) (hp : p ∈ primes) (e : ℕ)
    (safe : avoids (extra ++ seeds) p e) : ¬11 ∣ e ∧ (p = 47 → ¬23 ∣ e) := by
  have all : ∀ q ∈ primes, ∃ r ∈ extra ++ seeds, r.p = q ∧ r.k = 11 := by decide +kernel
  have more : ∃ r ∈ extra ++ seeds, r.p = 47 ∧ r.k = 23 := by decide +kernel
  obtain ⟨r,hr,ep,ek⟩ := all p hp
  obtain ⟨d,hd,dp,dk⟩ := more
  exact ⟨ek ▸ safe r hr ep, fun h => dk ▸ safe d hd (dp.trans h.symm)⟩

/-- Any witness on 15 through 32 primes has an exponent of at least 129. -/
theorem large_exponent {n : ℕ} (lo : 15 ≤ n) (hi : n ≤ 32) (x : Fin n → ℕ) (y : ℕ)
    (hx : ∀ j, 0 < x j)
    (hy : (∏ j : Fin n, (Nat.nth Nat.Prime j.val ^ x j - 1)) = y ^ 2) :
    ∃ i, 128 < x i := by
  by_contra! bounded
  have hp (j : Fin n) := access j.val (lt_of_lt_of_le j.isLt hi)
  have hxe (j : Fin n) : x j ∈ List.range' 1 128 :=
    List.mem_range'.mpr ⟨x j - 1, by have := bounded j; omega, by simp; have := hx j; omega⟩
  let Safe := fun D => ∀ j : Fin n, avoids D (Nat.nth Nat.Prime j.val) (x j)
  have init : Safe seeds := by
    intro i r hr
    exact exclude x hp hxe hy [] (by simp [avoids]) r (initial r hr) i
  have step (D rows : List Row) (hd : Safe D) (hv : verified D rows) : Safe (rows ++ D) := by
    induction rows generalizing D with
    | nil => simpa
    | cons r rs ih =>
      rw [verified] at hv
      have hs : Safe (r :: D) := by
        intro j d hm
        rcases List.mem_cons.mp hm with h | h
        · subst d
          exact exclude x hp hxe hy D hd r hv.1 j
        · exact hd j d h
      have h := ih _ hs hv.2
      intro j d hm
      apply h j d
      simpa only [List.mem_append,List.mem_cons,or_assoc,or_left_comm,or_comm] using hm
  have allgood (i : Fin n) := coverage _ (hp i) _ (step seeds extra init rest i)
  rcases OMA.R_mo_379789_R1.forced_exponent lo hi x y hx hy with h | ⟨i, _, h⟩
  · exact (allgood ⟨14, by omega⟩).2 (OMA.R_mo_379789_R1.prime_at 14 (by decide)) h
  · exact (allgood i).1 h

/-- Remove the factor at a maximal exponent. Its ratio to the remaining
product is a rational square, expressed here without denominators. -/
private def Ratio (n : ℕ) : Prop :=
  ∃ (i : Fin n) (x : Fin n → ℕ) (u v : ℕ),
    128 < x i ∧ (∀ j, 0 < x j ∧ x j ≤ x i) ∧ 0 < v ∧
    (Nat.nth Nat.Prime i.val ^ x i - 1) * u^2 =
      (∏ j ∈ Finset.univ.erase i, (Nat.nth Nat.Prime j.val ^ x j - 1)) * v^2

private theorem square_of_ratio {a b u v : ℕ} (hv : 0 < v)
    (h : a * u^2 = b * v^2) : ∃ y : ℕ, a * b = y^2 := by
  have he : (a * u)^2 = v^2 * (a * b) := by
    calc
      _ = a * (a * u^2) := by ring
      _ = _ := by rw [h]; ring
  obtain ⟨y,hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 2 ≠ 0)).mp (show v^2 ∣ (a*u)^2 from ⟨_,he⟩)
  rw [hy,mul_pow] at he
  exact ⟨y, Nat.eq_of_mul_eq_mul_left (pow_pos hv 2) he.symm⟩

theorem ratio_iff {n : ℕ} (lo : 15 ≤ n) (hi : n ≤ 32) :
    Ratio n ↔ ∃ (x : Fin n → ℕ) (y : ℕ), (∀ j, 0 < x j) ∧
      (∏ j : Fin n, (Nat.nth Nat.Prime j.val ^ x j - 1)) = y ^ 2 := by
  constructor
  · rintro ⟨i,x,u,v,_,hx,hv,h⟩
    obtain ⟨y,hy⟩ := square_of_ratio hv h
    refine ⟨x,y,fun j => (hx j).1,?_⟩
    exact (Finset.mul_prod_erase Finset.univ
      (fun j : Fin n => Nat.nth Nat.Prime j.val ^ x j - 1) (Finset.mem_univ i)).symm.trans hy
  · rintro ⟨x,y,hx,hy⟩
    obtain ⟨j,hj⟩ := large_exponent lo hi x y hx hy
    obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ x ⟨j, Finset.mem_univ j⟩
    let f := fun k : Fin n => Nat.nth Nat.Prime k.val ^ x k - 1
    have hfi : 0 < f i := Nat.sub_pos_of_lt
      (one_lt_pow₀ (Nat.prime_nth_prime i.val).one_lt (hx i).ne')
    have he : f i * (∏ k ∈ Finset.univ.erase i, f k) = y^2 :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).trans hy
    refine ⟨i,x,y,f i,hj.trans_le (hmax j (Finset.mem_univ j)),
      fun k => ⟨hx k,hmax k (Finset.mem_univ k)⟩,hfi,?_⟩
    change f i * y^2 = (∏ k ∈ Finset.univ.erase i, f k) * (f i)^2
    rw [← he]
    ring

/-- The lengths before 89 first appears in the prime list. -/
def H1 : Prop := ∀ n : ℕ, 15 ≤ n → n ≤ 23 → Ratio n

/-- The lengths that include 89. -/
def H2 : Prop := ∀ n : ℕ, 24 ≤ n → n ≤ 32 → Ratio n

theorem necessary (h : OMA.R_mo_379789_R1.H1) : H1 ∧ H2 := by
  have get (n : ℕ) (lo : 15 ≤ n) (hi : n ≤ 32) : Ratio n := by
    obtain ⟨x,y,hx,_,hy⟩ := h n lo hi
    exact (ratio_iff lo hi).mpr ⟨x,y,hx,hy⟩
  exact ⟨fun n lo hi => get n lo (by omega), fun n lo hi => get n (by omega) hi⟩

theorem main : H1 → H2 → OMA.R_mo_379789_R1.H1 := by
  intro h₁ h₂ n lo hi
  have r : Ratio n := by
    by_cases h : n ≤ 23
    · exact h₁ n lo h
    · exact h₂ n (by omega) hi
  obtain ⟨x,y,hx,hy⟩ := (ratio_iff lo hi).mp r
  exact ⟨x,y,hx,OMA.R_mo_379789_R1.forced_exponent lo hi x y hx hy,hy⟩

end OMA.R_mo_379789_R1_H1_R2
