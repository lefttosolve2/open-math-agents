import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @alanaut24

/-!
Complete proof of the sole repeated odd prime power 3^7 branch with even binary
exponent a and 16 not dividing a. The three possible residue classes are
2 modulo 4, 4 modulo 8, and 8 modulo 16. Cancel their forced simple-prime
support and a known binary-seed divisor, leaving only three-power successor
budgets of four, three, and three. Three finite searches, partitioned into independently checked chunks and using
bounded subproduct enumeration, exclude the resulting
product ratios for a >= 128, stronger than the registered cutoff of 262.

The finite-search checker adapts @gregplumbly's PR #41247, @aroth01's checker,
and @adammcarter's merged path/tail bounds and source framework. Every omitted
candidate has a checked proper-divisor certificate. Independent exact-integer
replays verified all three searches; local Lean checking was not used.
-/

/-!
Unchecked deterministic finite-search certificate for sole repeated prime power 3^7,
branch two_mod_four, after cancellation of the fixed prime support.
The residual target is 405/256; the remaining 3-budget is 4.

The checker adapts @gregplumbly's PR #41247, @aroth01's finite-search checker,
and @adammcarter's merged path/tail bounds. Every composite certificate is an
explicit proper divisor or a gcd checked to be a proper divisor.
GitHub Lean checking remains required; no local Lean was downloaded.
-/

namespace Erdos1052Sole3SevenTwoCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A numerical accelerator only: every accepted gcd is checked as a proper divisor. -/
def witnessProduct : ℕ := 56946911532037460367712724412330633890251052297055438942694166501006874488215580817892372432827412273420534681197008669696522498017715759325149067345436377644032205779125654100855412140420599146936462195705754997238275263581993155160432141466187797868300729566511195867569096756468257268828354830280028660338383008108822395662194270867686895797616107927524923759970657544393233901940353310993559550277375882397586935857182190750593940481108382623804932025165360163347937610801890504120452523236997813768468315060338378537168386911736743688218643414772487984399756610372889475403902863506642652984436592324859767321158267075628171017939717373187267232244022541219051130829145749418909692124949061984001157867448281033433357141920505356853443105220744635261250836400638998660984244772804385215721747961939489877531546020485424535394663266197824465522236471271241279988753356233717909034089270602016805125333708988720210647510822541045567608169279690138096192057010291706833923140638443338840689819285115034395068391759899746757506006052831775669426065718852954556986675538490060360523886973016773546716581823464566058324478058259774232458384872397318929284209554540301319262171269752350748631288652419525649151382441371146234000790038463842989771269766422071600902524086690259104683404207387006573815621986789453035090118993710600322731624111187475747493091550004724381569837244027132097604402070062113190857202385383619853067696455296958026557839001711687102454584745135493266492070184917628597131901063115711388925332382338554712088789437369448571360699187435287646080288321550106248451766148434483450114382832177883219230195097476801715895521151565234250535188171458616551245936902570709267159077092742045501554405462897193198589882115073233319366402569722162474714005160092839712043781832858080293340097504275953681534368650383325493002301165003637051120085308759112944938346489131436983545546986760109192686530907669997892609965541619396987031506539272225261830255042698544987686897311760900731693440328864480721243076685174975284570136238767091568138083892619743239236184105149807745891772561824690227899739216993939913917222405175807293399719619343898730244366753822710768380385636196058673984964620231710967941353238736714141654848243097831648294481689711965964450098001308475828051908976260064249952188378858845037433249791945142685893664949214985987741149487968790000367836861545226523404646016297296996861885596145279335344948301656894014754026759123119224086018579631462038316473967951519108137178245593673679967081632191671171763689673032234398586479711864134974661544134315983797788214100388502919808405557898677504090675553552920847028387251440580941640676675517650560018981395143676448201854595337413673007870642288127021755948519321419349252241404062909927592503212233799499188658732268333346627821889308152835733288926095831912612737882210128153707486708335194793888976706569527295849010986545630934856118508764060390576256112399131979592710507423861599931459666121491043053303566256150507784003481271859045545148352611961238052025370023578838258670869875706351894616296563918975239777913121672464444135725534521917808627962241769966609573429558845476126333282578422795374895191114726841335562436318021336413035562893753819000199969764246973593133768254826460761978503218303906098434566379172776166086234853978741627004207547480517382504217542805411919935798115058897525452245234806357947276928822236094329254595629157488488258363797288392077816276062610536689783406641214514743431021210759376803477052443014575243051639517984672730977303954443783700787953675783857984090484434047451345643174910153476593117444496926527538837956805677761922389683576225569389583641765304832008200771139144633594979561627045472243166950898189315517052145248286350477462635269310364837225257428863560423844735851777012596824651487424379603645154533687057247592003232048531650522058490526824527440814259287453927809315190773754320917961463679905032045494033397966645647483954949216374559956157387487626774723348883028827889780265873239579722994244694670629168161768223929077783136092154873168092929267089621711160761118674790592967248359391253540439888630653084955089135126073877342776246127506505615357241216695738329929306415107678501552600074062298879848517841064568959794225680522605925421848793544132363963513852022659259844918462366828939217423456905879745484634212993653766441863431890688723376323247177792918296454113055879574451151504395299844293400308136926554016036387030906423338289550611466452766178119425580667890846068488731147642490189228870339496270153309552418221341212520243650465127007459092948704042575973528569666231935696180500420129463842865607532211677351824425703483131649481005417014769426887389698081798606802753049321541647623266023954103970811641335464942252307827163012720725033152134167133463637653969805544167925515670504931190368237629621848110454863576302726160100601990989684111614956097648523452193690116653079423555397965086924829289564032144643735604078429643393814473276674178135255950602781304938546865147551904915481645226535439997092917804836765989444184013597212436688083915424754817740277818027782105424362462165

/-- Cheap factors handle common composites; gcd avoids scanning all factors on primes. -/
def fallbackValues : List ℕ := [1681, 11461, 3869, 4307, 7181, 25573, 3127, 3149, 3569, 5671, 5969, 8321, 8927, 9263, 12449, 12533, 12667, 13207, 22577, 23489, 24209, 51353, 52271, 192911, 193429, 229597, 298139, 314521, 413983, 619747, 1665803, 1839337, 2372141, 3006499]

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
     else if v ∈ F ∧ v ∉ fallbackValues then false
     else F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0))

private theorem any_factor_sound {F : List ℕ} {v : ℕ}
    (h : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := h
  exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · exact any_factor_sound hsmall
  · dsimp only at hlarge
    by_cases h1 : Nat.gcd v witnessProduct = 1
    · simp only [if_pos h1, Bool.false_eq_true] at hlarge
    by_cases hg : 1 < Nat.gcd v witnessProduct ∧ Nat.gcd v witnessProduct < v
    · exact ⟨Nat.gcd v witnessProduct, hg.1, hg.2, Nat.gcd_dvd_left v witnessProduct⟩
    by_cases hh : v ∈ F ∧ v ∉ fallbackValues
    · simp only [if_neg h1, if_neg hg, if_pos hh, Bool.false_eq_true] at hlarge
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg, if_neg hh] using hlarge
    exact any_factor_sound hF

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 5).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 405 * X.prod ≤ 512 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 5 == 0 then 3 else 4

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 512 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 405 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 512 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 405 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 5 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 405 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 512 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 405 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 405 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (512 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (512 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 512 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (512 / 405) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 512 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 405 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 512 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 405 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (512 / 405) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (512 / 405) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 512 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 405 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (512 / 405) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (512 / 405) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (512 / 405) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (512 / 405) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (512 / 405) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (512 / 405) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/-- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 41, 53, 47, 59, 61, 79, 71, 83, 113, 67, 73, 97, 89, 101, 127, 173, 151, 167, 107, 103, 157, 149, 109, 137, 163, 181, 281, 131, 139, 179, 191, 199, 211, 223, 251, 283, 233, 241, 239, 271, 313, 193, 197, 227, 347, 457, 367, 419, 571, 229, 307, 491, 509, 257, 277, 317, 389, 421, 557, 677, 709, 263, 269, 293, 337, 431, 887, 1877, 331, 353, 373, 379, 409, 449, 463, 563, 569, 821, 839, 853, 1033, 443, 467, 487, 547, 617, 631, 937, 1091, 311, 433, 503, 541, 593, 743, 941, 1109, 1187, 1223, 1607, 349, 359, 397, 439, 461, 479, 601, 613, 619, 641, 661, 683, 701, 761, 877, 881, 971, 1051, 1093, 1123, 1201, 1277, 1531, 1699, 1741, 2707, 2861, 383, 521, 523, 577, 587, 599, 607, 647, 739, 751, 811, 829, 859, 911, 953, 967, 977, 1181, 1289, 1297, 1307, 1321, 1367, 1609, 1723, 1913, 2069, 2137, 2879, 3109, 5821, 401, 643, 653, 691, 733, 769, 787, 823, 827, 857, 863, 883, 919, 929, 991, 1013, 1031, 1039, 1061, 1153, 1171, 1217, 1229, 1249, 1319, 1381, 1409, 1447, 1453, 1481, 1483, 1493, 1511, 1571, 1681, 1733, 1873, 1889, 1999, 2017, 2129, 2143, 2153, 2239, 2381, 2383, 2543, 2801, 2953, 3037, 3181, 3433, 3833, 5779, 6737, 8123, 11461, 673, 719, 727, 757, 773, 797, 809, 1009, 1063, 1069, 1087, 1103, 1117, 1151, 1213, 1237, 1259, 1279, 1283, 1291, 1303, 1373, 1399, 1423, 1429, 1451, 1487, 1543, 1597, 1613, 1627, 1637, 1657, 1667, 1721, 1753, 1777, 1789, 1801, 1823, 1901, 1907, 1949, 1973, 1987, 1997, 2089, 2099, 2111, 2113, 2207, 2221, 2267, 2273, 2281, 2309, 2339, 2351, 2417, 2423, 2441, 2531, 2551, 2621, 2633, 2683, 2699, 2731, 2803, 2819, 2837, 2851, 2857, 2927, 2963, 3001, 3019, 3089, 3137, 3163, 3167, 3259, 3299, 3301, 3313, 3389, 3407, 3461, 3511, 3527, 3559, 3673, 3767, 3793, 3869, 3877, 4003, 4127, 4241, 4271, 4297, 4307, 4337, 4423, 4457, 4507, 4651, 4733, 4993, 5011, 5167, 5651, 5669, 5743, 6197, 6329, 6361, 6803, 6983, 6997, 7019, 7181, 7607, 8117, 8669, 8779, 8821, 9007, 9829, 10267, 10321, 11467, 11839, 12227, 12239, 13963, 14639, 25573, 29753, 35081, 43283, 192391, 499, 659, 947, 997, 1097, 1129, 1193, 1231, 1301, 1427, 1433, 1439, 1459, 1471, 1489, 1523, 1549, 1553, 1559, 1567, 1583, 1619, 1621, 1747, 1759, 1783, 1811, 1831, 1861, 1879, 1979, 1993, 2003, 2027, 2029, 2039, 2053, 2081, 2161, 2213, 2243, 2251, 2269, 2287, 2293, 2333, 2341, 2357, 2377, 2389, 2399, 2411, 2437, 2447, 2467, 2473, 2477, 2549, 2557, 2609, 2657, 2663, 2671, 2713, 2729, 2741, 2753, 2777, 2789, 2797, 2833, 2843, 2903, 2969, 2999, 3041, 3049, 3079, 3119, 3121, 3127, 3149, 3169, 3187, 3229, 3251, 3257, 3323, 3331, 3371, 3391, 3449, 3457, 3463, 3499, 3529, 3541, 3547, 3569, 3607, 3643, 3659, 3671, 3691, 3697, 3719, 3727, 3761, 3779, 3797, 3823, 3851, 3863, 3917, 3929, 3931, 3947, 4001, 4021, 4027, 4079, 4091, 4093, 4099, 4129, 4133, 4153, 4201, 4211, 4219, 4231, 4243, 4339, 4391, 4421, 4483, 4493, 4517, 4519, 4523, 4549, 4591, 4597, 4603, 4621, 4637, 4663, 4691, 4703, 4721, 4751, 4799, 4813, 4861, 4933, 4967, 4969, 4973, 4987, 5023, 5051, 5059, 5077, 5087, 5099, 5113, 5119, 5153, 5179, 5189, 5197, 5237, 5279, 5281, 5303, 5309, 5333, 5351, 5393, 5399, 5407, 5431, 5477, 5483, 5507, 5521, 5527, 5591, 5639, 5647, 5671, 5737, 5827, 5843, 5861, 5881, 5923, 5939, 5969, 5981, 6011, 6043, 6091, 6113, 6131, 6173, 6229, 6247, 6271, 6287, 6301, 6337, 6343, 6353, 6421, 6469, 6473, 6563, 6581, 6607, 6659, 6661, 6689, 6703, 6761, 6829, 6899, 6959, 7027, 7079, 7109, 7127, 7151, 7207, 7237, 7247, 7253, 7369, 7417, 7433, 7507, 7523, 7529, 7547, 7669, 7681, 7687, 7817, 7879, 7927, 7951, 8009, 8081, 8089, 8093, 8219, 8311, 8321, 8329, 8353, 8423, 8431, 8443, 8461, 8543, 8563, 8599, 8677, 8689, 8719, 8747, 8753, 8819, 8863, 8927, 8941, 9001, 9013, 9043, 9091, 9103, 9133, 9173, 9203, 9241, 9263, 9473, 9479, 9613, 9719, 9721, 9811, 10007, 10099, 10151, 10159, 10243, 10289, 10331, 10333, 10369, 10453, 10459, 10513, 10589, 10667, 10687, 10733, 10859, 10909, 11069, 11071, 11083, 11159, 11173, 11251, 11351, 11353, 11393, 11593, 11779, 11909, 11981, 12113, 12161, 12211, 12263, 12373, 12391, 12449, 12511, 12533, 12619, 12667, 12973, 13009, 13093, 13099, 13177, 13207, 13229, 13291, 13297, 13331, 13337, 13367, 13381, 13397, 13441, 13469, 13523, 13553, 13619, 13681, 13691, 13693, 13729, 13757, 13807, 13877, 13901, 13931, 13967, 13997, 14029, 14033, 14207, 14303, 14327, 14389, 14557, 14561, 14657, 14797, 14821, 14867, 14923, 14983, 15017, 15061, 15077, 15193, 15217, 15241, 15277, 15619, 15641, 15649, 15761, 15877, 15887, 16061, 16139, 16187, 16273, 16381, 16447, 16451, 16453, 16561, 16567, 16661, 16943, 16979, 17033, 17093, 17257, 17291, 17341, 17359, 17449, 17627, 17839, 17911, 18251, 18371, 18541, 18583, 18719, 19009, 19069, 19427, 19501, 19571, 19819, 19889, 19979, 19991, 20047, 20051, 20089, 20333, 20399, 20411, 20479, 20509, 20807, 20897, 21107, 21407, 21433, 21481, 21673, 21841, 22153, 22259, 22577, 22613, 22619, 22643, 22721, 22739, 22973, 23039, 23057, 23189, 23489, 23497, 23531, 23627, 23761, 23789, 23827, 23879, 23911, 24023, 24151, 24169, 24203, 24209, 24469, 24517, 24767, 24821, 25037, 25097, 25121, 25153, 25243, 25793, 26107, 26513, 26597, 26627, 26981, 27103, 27551, 27617, 27793, 28001, 28069, 28183, 28309, 28411, 28607, 28627, 28643, 28649, 29023, 29311, 29401, 29959, 30431, 30671, 30829, 31013, 31511, 31627, 31643, 32089, 32203, 32531, 32611, 32801, 33179, 33301, 33349, 33479, 33601, 33619, 33641, 33773, 33997, 34591, 34883, 35159, 35449, 36073, 36131, 36251, 36683, 37313, 37379, 38167, 38287, 38557, 38629, 38677, 39199, 39293, 39503, 39863, 40031, 40039, 40177, 40213, 40237, 40387, 40471, 40529, 40597, 40739, 40763, 41351, 41777, 42017, 42193, 42223, 42379, 42533, 42643, 42727, 42853, 42923, 43093, 43133, 44129, 44657, 45259, 45497, 46309, 47123, 47543, 47743, 48121, 48487, 48589, 49411, 49627, 49823, 50647, 50857, 51169, 51349, 51353, 51449, 51599, 51659, 52121, 52271, 52627, 53197, 53773, 53899, 54101, 54403, 54493, 54617, 54851, 55823, 56239, 56857, 56957, 57349, 57457, 58099, 58153, 59621, 59671, 59743, 59809, 60449, 62143, 62233, 62591, 62903, 63697, 64283, 64853, 64927, 65173, 65437, 66697, 67213, 67931, 68239, 69859, 69941, 70157, 70223, 70237, 72337, 72421, 73061, 73951, 74293, 74381, 74887, 74891, 76289, 76667, 76831, 77017, 77617, 77863, 78437, 79393, 79559, 80447, 80527, 81097, 82657, 82811, 82889, 83063, 83869, 84649, 85009, 87151, 88721, 88747, 89371, 89519, 89527, 89833, 93893, 93911, 95189, 95231, 95723, 97973, 99089, 99317, 100361, 102061, 102679, 104087, 104347, 105173, 105667, 105983, 106397, 107227, 107791, 107827, 107881, 108881, 109537, 111581, 112249, 112997, 114769, 115823, 117023, 117251, 117973, 119921, 121501, 123121, 124693, 128291, 129229, 131297, 131701, 131711, 131861, 133979, 135533, 136739, 137573, 139273, 140449, 144577, 144779, 145177, 146317, 146833, 147449, 147661, 147997, 153269, 155501, 157351, 157483, 157733, 160159, 161839, 161873, 163771, 165719, 166429, 169633, 172607, 176807, 180751, 182803, 188311, 191089, 192911, 193373, 193429, 194309, 200609, 203999, 205063, 207593, 210127, 210437, 211969, 215447, 218611, 221623, 221807, 222659, 224299, 225499, 227431, 229597, 229627, 229727, 236429, 236477, 241861, 244547, 244877, 248021, 249097, 252481, 252691, 261071, 264553, 267593, 270593, 274529, 277331, 284161, 285469, 288577, 291833, 292661, 298139, 299317, 303469, 304961, 308813, 314521, 316321, 318407, 326147, 330409, 331613, 341813, 342673, 347731, 351919, 355753, 361223, 376793, 379787, 380131, 394039, 398887, 401161, 401839, 402559, 408803, 413983, 421559, 443059, 463973, 477811, 481721, 490249, 501037, 524047, 530293, 542071, 547823, 557639, 559201, 564359, 569729, 570569, 571973, 582887, 585551, 605221, 619747, 628037, 632447, 685519, 703981, 714551, 752299, 768983, 770101, 816329, 852623, 889873, 903359, 912053, 919859, 923453, 940361, 953831, 983579, 1027003, 1127969, 1244687, 1361963, 1423237, 1435339, 1598827, 1665803, 1715537, 1808699, 1839337, 1889617, 1907377, 1922663, 1934489, 2198003, 2207017, 2372141, 2451641, 2472227, 2533667, 2552761, 2642149, 2893879, 3006499, 3024733, 3056329, 3102817, 3127087, 3320081, 3341069, 3546451, 3885499, 4366303, 4398431, 4634521, 4991303, 5110579, 5474363, 5849203, 7391777, 7601059, 8479057, 9271193, 9493741, 10199701, 14919467, 16894441, 17676149, 30170713, 47148307, 48393413, 164146289]

/-- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 5).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-! Bounded proof chunks with explicit previously proved state boundaries.
The holes pattern follows @aroth01 #42246 and the credited submission #43638. -/
/-- Bounded exhaustive search; every accepting leaf is an exact contradiction. -/
def chunkSearch (holes : List (List ℕ × List ℕ × ℕ)) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if (X, Y, N) ∈ holes then true
      else if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && chunkSearch holes fuel X Y N'
        else decide (N ∉ X) && chunkSearch holes fuel (N :: X) Y N && chunkSearch holes fuel X (N :: Y) N

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      chunkSearch holes fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [chunkSearch] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hstep : winOk X Y factors N (advance X Y N) = true ∧
            chunkSearch holes fuel X Y (advance X Y N) = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact chunk_sound C holes hh fuel X Y (advance X Y N) hstep.2 (extend C hs hstep.1)
      · have hstep : (N ∉ X ∧ chunkSearch holes fuel (N :: X) Y N = true) ∧
            chunkSearch holes fuel X (N :: Y) N = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N hstep.1.2 (incl hs hy hstep.1.1)
        · exact chunk_sound C holes hh fuel X (N :: Y) N hstep.2 (excl hs hy)


-- Chunk 0: 16185 search states, depth 77.
private def chunkX0 : List ℕ := [131071, 69247, 8191, 751, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7]
private def chunkY0 : List ℕ := [5955241, 5863807, 4579327, 4194271, 3358471, 2664967, 2479801, 2215903, 1048447, 851863, 839617, 805687, 699007, 567943, 524287, 499711, 335743, 262111, 190753, 138493, 101503, 91621, 71551, 56263, 31231, 20983, 16381, 15493, 6343, 6007, 5503, 4327, 3301, 1951, 1663, 1117, 487, 103, 67, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked0 : chunkSearch [] 320 chunkX0 chunkY0 6152191 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 6152191 → False := by
  apply chunk_sound C [] ?_ 320 chunkX0 chunkY0 6152191 chunkChecked0
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 1: 16380 search states, depth 104.
private def chunkX1 : List ℕ := [262111, 69247, 8191, 751, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7]
private def chunkY1 : List ℕ := [499711, 335743, 190753, 138493, 131071, 101503, 91621, 71551, 56263, 31231, 20983, 16381, 15493, 6343, 6007, 5503, 4327, 3301, 1951, 1663, 1117, 487, 103, 67, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked1 : chunkSearch [] 320 chunkX1 chunkY1 524221 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 524221 → False := by
  apply chunk_sound C [] ?_ 320 chunkX1 chunkY1 524221 chunkChecked1
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 2: 22188 search states, depth 113.
private def chunkX2 : List ℕ := [69247, 8191, 751, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7]
private def chunkY2 : List ℕ := [101503, 91621, 71551, 56263, 31231, 20983, 16381, 15493, 6343, 6007, 5503, 4327, 3301, 1951, 1663, 1117, 487, 103, 67, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked2 : chunkSearch [(chunkX0, chunkY0, 6152191), (chunkX1, chunkY1, 524221)] 320 chunkX2 chunkY2 131071 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 131071 → False := by
  apply chunk_sound C [(chunkX0, chunkY0, 6152191), (chunkX1, chunkY1, 524221)] ?_ 320 chunkX2 chunkY2 131071 chunkChecked2
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill0 C
  · exact chunkKill1 C

-- Chunk 3: 16460 search states, depth 68.
private def chunkX3 : List ℕ := [8191, 751, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7]
private def chunkY3 : List ℕ := [101503, 91621, 71551, 69247, 56263, 31231, 20983, 16381, 15493, 6343, 6007, 5503, 4327, 3301, 1951, 1663, 1117, 487, 103, 67, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked3 : chunkSearch [] 320 chunkX3 chunkY3 131071 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 131071 → False := by
  apply chunk_sound C [] ?_ 320 chunkX3 chunkY3 131071 chunkChecked3
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 4: 18781 search states, depth 91.
private def chunkX4 : List ℕ := [8191, 751, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7]
private def chunkY4 : List ℕ := [31231, 20983, 16381, 15493, 6343, 6007, 5503, 4327, 3301, 1951, 1663, 1117, 487, 103, 67, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked4 : chunkSearch [(chunkX2, chunkY2, 131071), (chunkX3, chunkY3, 131071)] 320 chunkX4 chunkY4 56263 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 56263 → False := by
  apply chunk_sound C [(chunkX2, chunkY2, 131071), (chunkX3, chunkY3, 131071)] ?_ 320 chunkX4 chunkY4 56263 chunkChecked4
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill2 C
  · exact chunkKill3 C

-- Chunk 5: 15763 search states, depth 84.
private def chunkX5 : List ℕ := [8191, 4327, 1951, 1663, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7]
private def chunkY5 : List ℕ := [131071, 16381, 15607, 5503, 1117, 751, 487, 103, 67, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked5 : chunkSearch [] 320 chunkX5 chunkY5 249727 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 249727 → False := by
  apply chunk_sound C [] ?_ 320 chunkX5 chunkY5 249727 chunkChecked5
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 6: 23433 search states, depth 116.
private def chunkX6 : List ℕ := [61, 47, 43, 31, 17, 13, 11, 7]
private def chunkY6 : List ℕ := [67, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked6 : chunkSearch [(chunkX4, chunkY4, 56263), (chunkX5, chunkY5, 249727)] 320 chunkX6 chunkY6 103 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 103 → False := by
  apply chunk_sound C [(chunkX4, chunkY4, 56263), (chunkX5, chunkY5, 249727)] ?_ 320 chunkX6 chunkY6 103 chunkChecked6
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill4 C
  · exact chunkKill5 C

-- Chunk 7: 20510 search states, depth 84.
private def chunkX7 : List ℕ := [1048447, 524287, 195967, 131071, 8191, 5503, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY7 : List ℕ := [883327, 841921, 499711, 272287, 262111, 210943, 130783, 68071, 55207, 50263, 48991, 34303, 31231, 26161, 16381, 15493, 13183, 3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked7 : chunkSearch [] 320 chunkX7 chunkY7 1048573 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 1048573 → False := by
  apply chunk_sound C [] ?_ 320 chunkX7 chunkY7 1048573 chunkChecked7
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 8: 17397 search states, depth 79.
private def chunkX8 : List ℕ := [63963007, 1048447, 524287, 499711, 210943, 131071, 8191, 5503, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY8 : List ℕ := [99551743, 67400743, 67108351, 33292033, 16777183, 11798431, 4194271, 3282463, 3135487, 2096893, 1397761, 1048573, 272287, 262111, 195967, 130783, 68071, 55207, 50263, 48991, 34303, 31231, 26161, 16381, 15493, 13183, 3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked8 : chunkSearch [] 320 chunkX8 chunkY8 127926013 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 127926013 → False := by
  apply chunk_sound C [] ?_ 320 chunkX8 chunkY8 127926013 chunkChecked8
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 9: 17875 search states, depth 67.
private def chunkX9 : List ℕ := [63963007, 1048573, 524287, 499711, 210943, 131071, 8191, 5503, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY9 : List ℕ := [100323367, 99551743, 67400743, 67108351, 33292033, 11798431, 4194271, 3282463, 3135487, 1397761, 1048447, 272287, 262111, 195967, 130783, 68071, 55207, 50263, 48991, 34303, 31231, 26161, 16381, 15493, 13183, 3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked9 : chunkSearch [] 320 chunkX9 chunkY9 127926013 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 127926013 → False := by
  apply chunk_sound C [] ?_ 320 chunkX9 chunkY9 127926013 chunkChecked9
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 10: 24121 search states, depth 97.
private def chunkX10 : List ℕ := [210943, 131071, 8191, 5503, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY10 : List ℕ := [272287, 262111, 195967, 130783, 68071, 55207, 50263, 48991, 34303, 31231, 26161, 16381, 15493, 13183, 3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked10 : chunkSearch [(chunkX8, chunkY8, 127926013), (chunkX9, chunkY9, 127926013)] 320 chunkX10 chunkY10 499711 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 499711 → False := by
  apply chunk_sound C [(chunkX8, chunkY8, 127926013), (chunkX9, chunkY9, 127926013)] ?_ 320 chunkX10 chunkY10 499711 chunkChecked10
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill8 C
  · exact chunkKill9 C

-- Chunk 11: 17765 search states, depth 86.
private def chunkX11 : List ℕ := [262111, 131071, 8191, 5503, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY11 : List ℕ := [499711, 272287, 210943, 195967, 130783, 68071, 55207, 50263, 48991, 34303, 31231, 26161, 16381, 15493, 13183, 3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked11 : chunkSearch [] 320 chunkX11 chunkY11 524221 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 524221 → False := by
  apply chunk_sound C [] ?_ 320 chunkX11 chunkY11 524221 chunkChecked11
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 12: 24545 search states, depth 74.
private def chunkX12 : List ℕ := [131071, 8191, 5503, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY12 : List ℕ := [130783, 68071, 55207, 50263, 48991, 34303, 31231, 26161, 16381, 15493, 13183, 3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked12 : chunkSearch [(chunkX7, chunkY7, 1048573), (chunkX10, chunkY10, 499711), (chunkX11, chunkY11, 524221)] 320 chunkX12 chunkY12 195967 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 195967 → False := by
  apply chunk_sound C [(chunkX7, chunkY7, 1048573), (chunkX10, chunkY10, 499711), (chunkX11, chunkY11, 524221)] ?_ 320 chunkX12 chunkY12 195967 chunkChecked12
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill7 C
  · exact chunkKill10 C
  · exact chunkKill11 C

-- Chunk 13: 20272 search states, depth 91.
private def chunkX13 : List ℕ := [5503, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY13 : List ℕ := [3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked13 : chunkSearch [(chunkX12, chunkY12, 195967)] 320 chunkX13 chunkY13 8191 = true := by
  decide +kernel
private theorem chunkKill13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX13 chunkY13 8191 → False := by
  apply chunk_sound C [(chunkX12, chunkY12, 195967)] ?_ 320 chunkX13 chunkY13 8191 chunkChecked13
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill12 C

-- Chunk 14: 15252 search states, depth 94.
private def chunkX14 : List ℕ := [13183, 8191, 1531, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY14 : List ℕ := [15493, 5503, 3061, 2143, 1951, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked14 : chunkSearch [] 320 chunkX14 chunkY14 16381 = true := by
  decide +kernel
private theorem chunkKill14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX14 chunkY14 16381 → False := by
  apply chunk_sound C [] ?_ 320 chunkX14 chunkY14 16381 chunkChecked14
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 15: 19141 search states, depth 82.
private def chunkX15 : List ℕ := [13183, 8191, 5503, 1951, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY15 : List ℕ := [2143, 1531, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked15 : chunkSearch [] 320 chunkX15 chunkY15 15607 = true := by
  decide +kernel
private theorem chunkKill15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX15 chunkY15 15607 → False := by
  apply chunk_sound C [] ?_ 320 chunkX15 chunkY15 15607 chunkChecked15
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 16: 18726 search states, depth 87.
private def chunkX16 : List ℕ := [8191, 5503, 1951, 383, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY16 : List ℕ := [13183, 2143, 1531, 823, 487, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked16 : chunkSearch [] 320 chunkX16 chunkY16 15607 = true := by
  decide +kernel
private theorem chunkKill16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX16 chunkY16 15607 → False := by
  apply chunk_sound C [] ?_ 320 chunkX16 chunkY16 15607 chunkChecked16
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 17: 15086 search states, depth 91.
private def chunkX17 : List ℕ := [4194271, 2096893, 1048573, 1048447, 524287, 131071, 8191, 5503, 823, 487, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY17 : List ℕ := [421527551, 321088511, 305410361, 214059007, 168069767, 140509183, 101803453, 54347627, 49938431, 33810431, 33554167, 26345471, 21174143, 20068031, 16706047, 12581357, 11798431, 10113023, 8386571, 7058047, 6291437, 4424411, 3293183, 1685503, 1397761, 1254251, 786431, 780287, 441127, 408431, 316031, 272287, 262111, 261031, 205823, 196583, 195071, 132071, 110281, 102911, 102107, 93503, 68071, 65257, 48767, 46751, 39503, 34303, 19751, 16381, 15583, 6143, 5843, 4937, 4127, 2143, 2063, 1607, 1523, 1031, 761, 617, 401, 383, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked17 : chunkSearch [] 320 chunkX17 chunkY17 530417023 = true := by
  decide +kernel
private theorem chunkKill17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX17 chunkY17 530417023 → False := by
  apply chunk_sound C [] ?_ 320 chunkX17 chunkY17 530417023 chunkChecked17
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 18: 24926 search states, depth 94.
private def chunkX18 : List ℕ := [1048447, 524287, 131071, 8191, 5503, 823, 487, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY18 : List ℕ := [786431, 780287, 441127, 408431, 316031, 272287, 262111, 261031, 205823, 196583, 195071, 132071, 110281, 102911, 102107, 93503, 68071, 65257, 48767, 46751, 39503, 34303, 19751, 16381, 15583, 6143, 5843, 4937, 4127, 2143, 2063, 1607, 1523, 1031, 761, 617, 401, 383, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked18 : chunkSearch [(chunkX17, chunkY17, 530417023)] 320 chunkX18 chunkY18 1048573 = true := by
  decide +kernel
private theorem chunkKill18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX18 chunkY18 1048573 → False := by
  apply chunk_sound C [(chunkX17, chunkY17, 530417023)] ?_ 320 chunkX18 chunkY18 1048573 chunkChecked18
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill17 C

-- Chunk 19: 15478 search states, depth 108.
private def chunkX19 : List ℕ := [131071, 8191, 5503, 823, 487, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY19 : List ℕ := [261031, 205823, 196583, 195071, 132071, 110281, 102911, 102107, 93503, 68071, 65257, 48767, 46751, 39503, 34303, 19751, 16381, 15583, 6143, 5843, 4937, 4127, 2143, 2063, 1607, 1523, 1031, 761, 617, 401, 383, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked19 : chunkSearch [(chunkX18, chunkY18, 1048573)] 320 chunkX19 chunkY19 262111 = true := by
  decide +kernel
private theorem chunkKill19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX19 chunkY19 262111 → False := by
  apply chunk_sound C [(chunkX18, chunkY18, 1048573)] ?_ 320 chunkX19 chunkY19 262111 chunkChecked19
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill18 C

-- Chunk 20: 15573 search states, depth 99.
private def chunkX20 : List ℕ := [8191, 5843, 823, 487, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY20 : List ℕ := [68071, 34303, 23371, 16381, 5503, 4937, 4127, 2143, 2063, 1607, 1523, 1031, 761, 617, 401, 383, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked20 : chunkSearch [] 320 chunkX20 chunkY20 93487 = true := by
  decide +kernel
private theorem chunkKill20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX20 chunkY20 93487 → False := by
  apply chunk_sound C [] ?_ 320 chunkX20 chunkY20 93487 chunkChecked20
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 21: 21689 search states, depth 94.
private def chunkX21 : List ℕ := [823, 487, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY21 : List ℕ := [5843, 5503, 4937, 4127, 2143, 2063, 1607, 1523, 1031, 761, 617, 401, 383, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked21 : chunkSearch [] 320 chunkX21 chunkY21 6143 = true := by
  decide +kernel
private theorem chunkKill21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX21 chunkY21 6143 → False := by
  apply chunk_sound C [] ?_ 320 chunkX21 chunkY21 6143 chunkChecked21
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 22: 15047 search states, depth 103.
private def chunkX22 : List ℕ := [823, 487, 127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY22 : List ℕ := [4937, 4127, 2143, 2063, 1607, 1523, 1031, 761, 617, 401, 383, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked22 : chunkSearch [(chunkX19, chunkY19, 262111), (chunkX20, chunkY20, 93487), (chunkX21, chunkY21, 6143)] 320 chunkX22 chunkY22 5503 = true := by
  decide +kernel
private theorem chunkKill22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX22 chunkY22 5503 → False := by
  apply chunk_sound C [(chunkX19, chunkY19, 262111), (chunkX20, chunkY20, 93487), (chunkX21, chunkY21, 6143)] ?_ 320 chunkX22 chunkY22 5503 chunkChecked22
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill19 C
  · exact chunkKill20 C
  · exact chunkKill21 C

-- Chunk 23: 17497 search states, depth 95.
private def chunkX23 : List ℕ := [127, 103, 67, 61, 43, 31, 17, 13, 11, 7]
private def chunkY23 : List ℕ := [401, 383, 257, 191, 47, 3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked23 : chunkSearch [(chunkX22, chunkY22, 5503)] 320 chunkX23 chunkY23 487 = true := by
  decide +kernel
private theorem chunkKill23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX23 chunkY23 487 → False := by
  apply chunk_sound C [(chunkX22, chunkY22, 5503)] ?_ 320 chunkX23 chunkY23 487 chunkChecked23
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill22 C

-- Chunk 24: 15295 search states, depth 112.
private def chunkX24 : List ℕ := [11, 7]
private def chunkY24 : List ℕ := [3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked24 : chunkSearch [(chunkX6, chunkY6, 103), (chunkX13, chunkY13, 8191), (chunkX14, chunkY14, 16381), (chunkX15, chunkY15, 15607), (chunkX16, chunkY16, 15607), (chunkX23, chunkY23, 487)] 320 chunkX24 chunkY24 13 = true := by
  decide +kernel
private theorem chunkKill24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX24 chunkY24 13 → False := by
  apply chunk_sound C [(chunkX6, chunkY6, 103), (chunkX13, chunkY13, 8191), (chunkX14, chunkY14, 16381), (chunkX15, chunkY15, 15607), (chunkX16, chunkY16, 15607), (chunkX23, chunkY23, 487)] ?_ 320 chunkX24 chunkY24 13 chunkChecked24
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill6 C
  · exact chunkKill13 C
  · exact chunkKill14 C
  · exact chunkKill15 C
  · exact chunkKill16 C
  · exact chunkKill23 C

-- Chunk 25: 245 search states, depth 23.
private def chunkX25 : List ℕ := []
private def chunkY25 : List ℕ := [3, 5, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked25 : chunkSearch [(chunkX24, chunkY24, 13)] 320 chunkX25 chunkY25 3 = true := by
  decide +kernel
private theorem chunkKill25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX25 chunkY25 3 → False := by
  apply chunk_sound C [(chunkX24, chunkY24, 13)] ?_ 320 chunkX25 chunkY25 3 chunkChecked25
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill24 C
/-- Complete finite search with no remaining arithmetic branch. -/
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 5, 23, 137, 547] : List ℕ), y ∉ P) : False := by
  apply chunkKill25 C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Sole3SevenTwoCertificate

/-!
Unchecked deterministic finite-search certificate for sole repeated prime power 3^7,
branch four_mod_eight, after cancellation of the fixed prime support.
The residual target is 459/256; the remaining 3-budget is 3.

The checker adapts @gregplumbly's PR #41247, @aroth01's finite-search checker,
and @adammcarter's merged path/tail bounds. Every composite certificate is an
explicit proper divisor or a gcd checked to be a proper divisor.
GitHub Lean checking remains required; no local Lean was downloaded.
-/

namespace Erdos1052Sole3SevenFourCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A numerical accelerator only: every accepted gcd is checked as a proper divisor. -/
def witnessProduct : ℕ := 51997185682890850996518797622100202614522828944322188833697319765384952446522037227834380014854561471337136989414235058389606056604236904882081163474107334293100346542244298841429941751596212789032699004061999963424294258336546753108456703799886943454520147350259288771251533824901396420325770682770675213643621984559394859988417267412569562896362667562027760549202531723774304222181125094326745701017458992787959088132864323816394896734450714807000351584969083012042879249569988960255626942566600725218511018108118224128183999812104868668445351351174903586182951108294665033715007358974033661957031381007039987157060532961036888492228167300636967346035490684971008626501672995914524555613055503581349102001969677366319945477848226416593977761023500169241426273724290950774605114490110060017226021775309255412845742901610983340879383579963040903169618571340445798517928646190206537875051840984963283669055067780634985403525758348855342891502177821061348408832347624423921872649099801631028239964261479034090097155668915930886895457881820241204671288665944313082737914501812536221985342334912118542484625863997897238581796956237985410479688821183946071481071370212286670882560695734510517931121595970430054805795943516395892873611410070284497237884275924517303660307303098122319806936324741719886240476060207947849582690284429002873386872388588303231118962277739035496985275918939806527636470384632201090016274736973614584060648154588866701232824192780622212226426935189463792938302169676523769130838737109839719313051491692389445875747920902228337966081248371369434928052802121510877333502279553938203280357959987228177251909429278201520846991780829910758686306633586282485466314589115935608965787629387399060886179675675237811757583223610420900701091813917621122788227451619873096251907495033893405097861588555911123471263517094060916024978679300353325590467652753141811934103433687200798887493209848805671166349399751770418151942206771427668391938904837827787337053829592144893209446701418438420280794826054082158179362901031587201222503758561936032035803352742127833691055529329155298740136755308528463920781163587974237497548766258543032695099908584095572593633594952993160141150062154628604722272678650891040825118493431817510249251409208556983352262633659360607672791865044422012433222363203403617589966765216003743239202283838920331178474313878486557372999082745783299889557948086857425137357880210834408828112978921525778602040330868214172260467249854412905255911493394070958260772241419186194294184373664001468523295749135579838370329445450431885059526630949071685546876884123380022666185749255459099177178358107647901191507066559444483422919759253278740101901630158223004078609799376715474558082613001834816887864223957214397717977972141910056034341020651797958619209429766825870610809292031689913070375087079766963464089043644838570426730777124032466959528383445175883803297143819393251107256972441587273740592132139223666780887363159010108940299361122327536794932509052454905190908286314087920198001793767431595146748524514971965051168476167806794705658731632292882974288147064086653145582941833889033594798014454687913104610267089300745051636546345200678227779903306791801102457910489527510752797669291249441461220962555492281049286429519654365934028811401121962479065566760822810929064155035096288862307520148435999299920046343136630767020594246448630139205564828054137360295594982017309290888626539025368660217224786990797395192063911057104654996723355415007340033452491778251985582024487113047551284547529828559922346334315992563538038517534342178416661651295508150183003162951290370529005220486192583436130928840512760953243312790938284602068869787672764730741629482100785652425709578118572410778424600900727823764427198794714164261356052237857700483180079120231813723398139293463665062550494848323572007247766546549935042471088637044299048075399760889659813159815273446698010392591167342048312274821667494449836710391507837608840759997204005020023975317945168511306859336962379826121339759297895229522150721245475237069336994864023956191389680177777193693980054876880633652752581710954993544779606007641228872312120376305155275557150690236576102743599242204962112380739703285851985257082577627324766622101677240662171483207884802893650907121633319016091246355528163999380449881374071634173453312076539432600208496624375461984497676348155661439194721863447542864560501117773199799690589026799905827238525875968977175014804893530835340951309060164760343657892576182163346777893126457333508403988928258412563413465505185052492655220790789143289489638580749375996484167633488812449674013803418851128837104454622394970739794866718693647190353651968644359709359077656869592540108929930160767031072812493872338951489637903644069724363783345575585853246141627536400898440294229000338355397219735114778001772727510855052373567194097593913589144302716098364386734634444976627064195776596231681398802815160631399873331815314694692844183219637204939347975520535713023743949073470741453925933102127604820678134627968215182083011962615740278104393935550188775674294712469501589415111957723277611029091323523039009441265771119571836642977470927367625271949226034474190853488458075814258475572058680165367242738913761829321955777511418823250603307467711703871998610096194678179059448829459080067374880279260137724017795107064595501517854905286461081198326649893644017310998410216992768115078615680251406371676961493623572016970917759602904315742476964196924890794466663719992302690447543732339643684815431896829266800821011569803135099437034436122299185888948364312278642881960656175565841811864797518541067314353963334245541622432803439823798307999114114145162510381095151764508650204193313076134996683615956167943597216016570928955332281736379187398561386568422693900465753786884850911919316985636696859347833453343513818231749678103336574544020693354602475847787239901399390847704701346276962612258838386575223637504968510109321963346994890525628158497257377907159330375205227113846017987420253262327614212165062077044642502422315223269699997315938899904348302739038354221449564272058962347277852629875497768916772250548543120579946731414480354636469448833911607809697664709908226719775715006528390025199691746971074300000372706539988094093839582098120191161247650839848929720820758957898217668524120468258477161972682936273645879400528306705740400528794218161152284305277699454240899400269449876176464159928016698128808642446027303106644064197429075931528259181827326193145265155425591179706214185170589501650390221381101660130700084101602238890721312431146737634721578950592700212783533149892192829542722125985823516045245206804824396470869833374529936148921685955012090376984887444719616144953358133587671651027644197761251045181511113247639165849572255715672722241204849766836567010728417769807191398003717947733548965000309066468037470251442517369094596259682522748257337160482326760385113224257909543587612344766263648911526793681259299071010505966292771414963870822770916751068627603379661611905990780269565704412009881627753318747929344298888278036974337347580676596340174664303052044084861370127188831772597523399779115573413961713174870353359624035586551801635169863226266403241404840888641564988169447901386052383019467386101471418048908633745566656717360282196961246191751629753517511518256875016360816005204994248574101052092915860693498887994305833775325702633145384863348221628218685151157502158092650908614450664539208752576546603289082909742883654459513784135655214150818621793836510500081143546281037747145744342816620069378515696235328985473935373778319773973770950533801691767109540061626380380576956030320751727560650946881761826035315802457922751176910191709673837057489755209176173885637810201572374333084730641058768723140364282452250615467877861995186494014611874305002088567681184684742300451850023842053413307083182918634792182379677847138830154164484230718880432786955372200887179026538389788633537083602149136821483727006745882449795253006067548913429831704106909786376920318174318277208578141790361601331501212803795946434904019277064067232118938023441215788616216904208862873785313714758459746889161836581705854883402111451998223409054923121732880362013203859445257509386156662481373825958837674429594824195549621392947944966004780908246390497429298078016034782758582087150224870515410232380285789954507957454240914520985190334653253678275883920262415866510958459844773435281783531231384022823274359602590931416885588460260058560583830628651920786852339282910097591869495938340432653546194854881439492336203024901547344432732890702261884174520055195762253085775587159262904147867067473389874293790576983073675551580518980531519922542908036676128817518588226234050312448086583279823081144456718414009911892101670016977297052915849115258936882064264512884569139326625520785216532658261596627875094912799508617579237449788323588292877719997324608777490287501923753550084327852381719129832933005457437183011408021092129987086907450951775868912154296031166823978257681811620892298624333822913677982847590979279444847706532479052877936044596891956073825795323500093636537370751929260620391456474521151321329821320024796251057993890968128607975123494663329521633008022951305830862477733411185976501217756518734696745656374987303584487584864090220967249038510534786052799559087761959092808515447448638096789644883788663511073137034612364940950097855818297535598315624157754202256818422307356771035118767610091853729487529213976627996538075310230227275997466490021781496676309580723621878982842032491790839217102621363491338611870652435861342916859779040875852326654475020458904063950385708394384350242467370749971969495828238992848037415748587026963165332783945048019722680361358440314491299804071789216037615968024842041609707500093083826968530645159890379965638344830720969282975951529614703827967332458775454426398189999960242227661333869879128076280492437856502764062804329050576745017115932364274432140220836182528065022796663084177212145351656971889210647700065654636028256674120925091106927786368361726112323915038050623240939399339095870856529404430477410324758087526484881165354196898810326588587986807798236872366016862183216629934866264508639027058156299470054609155159174138464471573809015886367169197888378266990330786774874884664633225422688799775473805769142546863690388189025765912089623183750821849658070059206297685

/-- Cheap factors handle common composites; gcd avoids scanning all factors on primes. -/
def fallbackValues : List ℕ := [1681, 3869, 3149, 8321, 3569, 4307, 11461, 3127, 5371, 6313, 15347, 19549, 5671, 5969, 7811, 8509, 9263, 12449, 12533, 12997, 43699, 6493, 7181, 8927, 11183, 12169, 13199, 13459, 17447, 18419, 18643, 22387, 23489, 25019, 25573, 27023, 28199, 45511, 51353, 52271, 76117, 101191, 105641, 128329, 135689, 159329, 193429, 229597, 293197, 502681, 524527, 685021, 832277, 1082087, 1084331, 1665803, 2372141, 5738113, 11048773, 12950461]

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
     else if v ∈ F ∧ v ∉ fallbackValues then false
     else F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0))

private theorem any_factor_sound {F : List ℕ} {v : ℕ}
    (h : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := h
  exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · exact any_factor_sound hsmall
  · dsimp only at hlarge
    by_cases h1 : Nat.gcd v witnessProduct = 1
    · simp only [if_pos h1, Bool.false_eq_true] at hlarge
    by_cases hg : 1 < Nat.gcd v witnessProduct ∧ Nat.gcd v witnessProduct < v
    · exact ⟨Nat.gcd v witnessProduct, hg.1, hg.2, Nat.gcd_dvd_left v witnessProduct⟩
    by_cases hh : v ∈ F ∧ v ∉ fallbackValues
    · simp only [if_neg h1, if_neg hg, if_pos hh, Bool.false_eq_true] at hlarge
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg, if_neg hh] using hlarge
    exact any_factor_sound hF

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 459 * X.prod ≤ 512 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 4 == 0 then 2 else 3

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 512 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 459 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 512 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 459 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 4 ∣ 3 ^ a * s) : 3 ^ 4 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 4 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 459 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 512 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 459 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 459 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (512 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (512 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 512 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (512 / 459) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 512 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 459 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 512 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 459 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (512 / 459) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (512 / 459) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 512 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 459 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 4 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (512 / 459) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (512 / 459) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (512 / 459) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (512 / 459) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (512 / 459) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (512 / 459) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/-- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 41, 53, 59, 47, 67, 83, 61, 79, 73, 71, 97, 107, 113, 101, 89, 173, 151, 103, 157, 149, 131, 127, 109, 163, 167, 137, 139, 211, 181, 191, 179, 239, 283, 197, 199, 223, 241, 227, 233, 193, 271, 277, 281, 251, 257, 313, 337, 293, 317, 367, 347, 229, 379, 389, 263, 269, 307, 373, 311, 349, 353, 461, 331, 419, 431, 509, 709, 563, 821, 383, 409, 463, 491, 557, 701, 443, 479, 503, 577, 673, 397, 449, 677, 761, 359, 401, 457, 661, 743, 421, 569, 571, 619, 631, 727, 857, 433, 439, 521, 613, 617, 769, 809, 1447, 487, 587, 593, 607, 1033, 1129, 1321, 467, 523, 641, 863, 887, 1531, 1607, 541, 647, 719, 739, 853, 1681, 2053, 653, 733, 773, 859, 967, 1013, 1171, 1187, 1277, 1289, 1987, 499, 691, 811, 839, 911, 947, 983, 1039, 1109, 1123, 1741, 2017, 643, 757, 829, 1009, 1051, 1103, 1151, 1223, 1453, 1723, 547, 659, 683, 751, 787, 827, 877, 919, 937, 941, 991, 1087, 1091, 1231, 1249, 1301, 1307, 1319, 1511, 1667, 1877, 2267, 2711, 797, 823, 953, 977, 1019, 1031, 1093, 1193, 1283, 1297, 1381, 1439, 1451, 1487, 1601, 1627, 1721, 1753, 1801, 1879, 1901, 2003, 2153, 2309, 3511, 3869, 599, 881, 883, 1069, 1181, 1201, 1213, 1229, 1279, 1327, 1367, 1399, 1429, 1483, 1571, 1613, 1621, 1699, 1709, 1777, 1871, 1873, 2039, 2099, 2113, 2347, 2617, 2801, 2819, 3149, 3677, 4519, 8321, 929, 971, 997, 1021, 1049, 1063, 1153, 1217, 1303, 1433, 1459, 1559, 1583, 1619, 1697, 1733, 1747, 1831, 1867, 1889, 1933, 1973, 1979, 1997, 2029, 2089, 2111, 2141, 2339, 2377, 2521, 2531, 2543, 2659, 2803, 2837, 2851, 2999, 3137, 3229, 3259, 3301, 3373, 3391, 3797, 4733, 4919, 5749, 17359, 1097, 1117, 1237, 1259, 1409, 1499, 1523, 1553, 1579, 1597, 1657, 1663, 1759, 1783, 1789, 1847, 1861, 1931, 1949, 2081, 2129, 2137, 2143, 2203, 2221, 2237, 2239, 2293, 2333, 2423, 2437, 2477, 2579, 2683, 2719, 2729, 2731, 2767, 2791, 2833, 2879, 2887, 2927, 2957, 2971, 3089, 3181, 3307, 3461, 3569, 3617, 3691, 3701, 3823, 4099, 4211, 4289, 4307, 4337, 4451, 4729, 5059, 5119, 5563, 5651, 6257, 6271, 7207, 10459, 11461, 601, 907, 1061, 1291, 1361, 1373, 1423, 1489, 1493, 1543, 1567, 1609, 1637, 1669, 1693, 1811, 1823, 1907, 1993, 1999, 2027, 2069, 2083, 2131, 2207, 2213, 2243, 2251, 2269, 2273, 2311, 2341, 2351, 2417, 2447, 2459, 2473, 2551, 2609, 2657, 2693, 2749, 2777, 2797, 2843, 2953, 3023, 3067, 3079, 3127, 3163, 3169, 3209, 3257, 3299, 3359, 3361, 3389, 3463, 3469, 3499, 3529, 3533, 3583, 3623, 3643, 3769, 3833, 3917, 4001, 4079, 4093, 4133, 4271, 4357, 4463, 4517, 4639, 4751, 4787, 4789, 4799, 4813, 4861, 4969, 5281, 5323, 5371, 5399, 5407, 5527, 5701, 5743, 5779, 5821, 5857, 5861, 6043, 6131, 6197, 6229, 6313, 6659, 6899, 7057, 7213, 7253, 7669, 7687, 8117, 8123, 8147, 8429, 8501, 8623, 9067, 9749, 10513, 10607, 12437, 12919, 13627, 13697, 15347, 19549, 19801, 20441, 32261, 1163, 1427, 1471, 1481, 1549, 1787, 1913, 1951, 2011, 2063, 2087, 2281, 2287, 2297, 2357, 2371, 2381, 2383, 2389, 2399, 2411, 2467, 2557, 2633, 2663, 2671, 2677, 2689, 2707, 2789, 2857, 2861, 2897, 2909, 2917, 2939, 2969, 3011, 3037, 3049, 3109, 3119, 3121, 3167, 3217, 3313, 3347, 3413, 3491, 3539, 3541, 3547, 3557, 3559, 3581, 3593, 3607, 3613, 3631, 3659, 3671, 3697, 3727, 3739, 3767, 3851, 3863, 3877, 3907, 3911, 3919, 3947, 4003, 4013, 4021, 4049, 4057, 4073, 4127, 4229, 4231, 4243, 4327, 4349, 4373, 4421, 4457, 4507, 4561, 4583, 4591, 4603, 4637, 4643, 4651, 4721, 4817, 4933, 4973, 4987, 5021, 5099, 5153, 5189, 5209, 5309, 5333, 5387, 5431, 5437, 5471, 5479, 5507, 5639, 5641, 5671, 5683, 5689, 5791, 5801, 5839, 5849, 5879, 5939, 5969, 6047, 6091, 6151, 6247, 6421, 6473, 6481, 6547, 6563, 6581, 6599, 6661, 6709, 6719, 6761, 6791, 6857, 6863, 6997, 7013, 7127, 7151, 7247, 7321, 7351, 7417, 7451, 7481, 7523, 7541, 7547, 7603, 7673, 7699, 7727, 7811, 7867, 7873, 8039, 8089, 8111, 8219, 8233, 8237, 8509, 8513, 8527, 8627, 8677, 8731, 8753, 8807, 8819, 8933, 8941, 9001, 9007, 9041, 9043, 9241, 9263, 9281, 9293, 9437, 9689, 9721, 10099, 10273, 10331, 10789, 10859, 10861, 11071, 11113, 11239, 11287, 11351, 11467, 11471, 11621, 11777, 11813, 11909, 12163, 12289, 12347, 12449, 12533, 12553, 12757, 12907, 12997, 13187, 13249, 13337, 13441, 13469, 13691, 14447, 14557, 14639, 14657, 14717, 15259, 15299, 15823, 15907, 16381, 16553, 17183, 17389, 17707, 17957, 17971, 18047, 18199, 18289, 18713, 19697, 20117, 20177, 20411, 20509, 20747, 21599, 23509, 23567, 23879, 25999, 26557, 26893, 27791, 29959, 30113, 30259, 30763, 31247, 31643, 32251, 33359, 33469, 33749, 34061, 34883, 37831, 40699, 41801, 43699, 46049, 50909, 56687, 60133, 66373, 67559, 69941, 89527, 104347, 119131, 183523, 194309, 2161, 2179, 2393, 2441, 2503, 2539, 2593, 2687, 2699, 2713, 2741, 2753, 2903, 3019, 3041, 3061, 3083, 3187, 3191, 3203, 3251, 3253, 3271, 3319, 3329, 3343, 3371, 3407, 3433, 3449, 3457, 3527, 3571, 3637, 3673, 3761, 3793, 3803, 3929, 3931, 3943, 3967, 3989, 4019, 4027, 4129, 4139, 4153, 4157, 4159, 4177, 4217, 4219, 4241, 4253, 4261, 4273, 4283, 4339, 4363, 4391, 4397, 4409, 4441, 4447, 4481, 4483, 4513, 4523, 4547, 4549, 4621, 4649, 4663, 4691, 4703, 4723, 4759, 4783, 4793, 4801, 4831, 4889, 4903, 4909, 4957, 4993, 4999, 5023, 5077, 5081, 5087, 5107, 5113, 5167, 5171, 5179, 5197, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5351, 5393, 5413, 5449, 5483, 5503, 5519, 5521, 5531, 5569, 5581, 5647, 5653, 5669, 5717, 5783, 5807, 5827, 5869, 5897, 5903, 5953, 5981, 5987, 6007, 6029, 6067, 6079, 6113, 6133, 6143, 6163, 6199, 6211, 6217, 6221, 6269, 6287, 6329, 6337, 6343, 6361, 6373, 6389, 6397, 6449, 6469, 6493, 6521, 6529, 6569, 6571, 6577, 6607, 6619, 6637, 6653, 6733, 6763, 6781, 6803, 6827, 6829, 6917, 6967, 6983, 6991, 7019, 7043, 7069, 7079, 7121, 7129, 7181, 7211, 7237, 7243, 7331, 7349, 7433, 7487, 7529, 7537, 7549, 7561, 7577, 7607, 7621, 7703, 7723, 7741, 7789, 7817, 7823, 7829, 7879, 7883, 7927, 7933, 7963, 7993, 8059, 8093, 8167, 8179, 8191, 8209, 8231, 8243, 8287, 8317, 8353, 8387, 8389, 8431, 8461, 8543, 8563, 8689, 8699, 8707, 8719, 8737, 8761, 8821, 8831, 8893, 8927, 8971, 9011, 9013, 9091, 9103, 9133, 9137, 9161, 9181, 9221, 9227, 9277, 9343, 9371, 9391, 9403, 9433, 9461, 9473, 9497, 9533, 9601, 9623, 9661, 9697, 9719, 9767, 9769, 9791, 9817, 9829, 9833, 9839, 9851, 9871, 9931, 9941, 9967, 9973, 10037, 10079, 10091, 10139, 10151, 10159, 10177, 10193, 10223, 10243, 10247, 10253, 10259, 10267, 10289, 10321, 10333, 10357, 10369, 10391, 10477, 10487, 10501, 10589, 10597, 10627, 10639, 10651, 10709, 10711, 10729, 10733, 10771, 10781, 10799, 10837, 10847, 10883, 10903, 10909, 10939, 10979, 11083, 11119, 11149, 11161, 11183, 11251, 11257, 11279, 11311, 11321, 11369, 11383, 11393, 11399, 11443, 11497, 11519, 11549, 11579, 11593, 11597, 11617, 11657, 11681, 11699, 11717, 11719, 11779, 11789, 11807, 11833, 11839, 11887, 11897, 11927, 11933, 11959, 11971, 11981, 12007, 12011, 12037, 12049, 12107, 12113, 12157, 12169, 12197, 12227, 12263, 12323, 12409, 12457, 12487, 12511, 12577, 12637, 12653, 12697, 12739, 12743, 12781, 12821, 12893, 12967, 12973, 12979, 12983, 13009, 13037, 13043, 13049, 13063, 13093, 13103, 13147, 13163, 13183, 13199, 13219, 13229, 13291, 13297, 13331, 13367, 13417, 13421, 13451, 13459, 13463, 13477, 13487, 13537, 13553, 13669, 13679, 13693, 13721, 13729, 13757, 13781, 13789, 13829, 13831, 13841, 13873, 13901, 13913, 13963, 14051, 14071, 14083, 14143, 14159, 14207, 14221, 14243, 14303, 14387, 14419, 14533, 14551, 14561, 14629, 14653, 14713, 14723, 14813, 14821, 14843, 14851, 14879, 14897, 14923, 14983, 15017, 15031, 15083, 15107, 15149, 15173, 15193, 15217, 15241, 15271, 15289, 15383, 15413, 15439, 15443, 15461, 15601, 15641, 15649, 15661, 15727, 15737, 15787, 15797, 15809, 15859, 15889, 15919, 15923, 15959, 16063, 16069, 16103, 16127, 16139, 16141, 16189, 16193, 16223, 16253, 16361, 16411, 16447, 16561, 16631, 16649, 16661, 16693, 16747, 16763, 16903, 16987, 16993, 17027, 17099, 17123, 17137, 17191, 17207, 17209, 17327, 17341, 17419, 17431, 17447, 17449, 17489, 17573, 17657, 17713, 17749, 17761, 17839, 17977, 17987, 17989, 18049, 18217, 18307, 18367, 18419, 18443, 18517, 18539, 18553, 18583, 18587, 18593, 18643, 18671, 18691, 18719, 18749, 18919, 18973, 19001, 19009, 19031, 19073, 19081, 19163, 19181, 19207, 19211, 19301, 19373, 19427, 19457, 19483, 19571, 19717, 19867, 19889, 19927, 19979, 19997, 20147, 20183, 20231, 20297, 20333, 20357, 20479, 20549, 20611, 20627, 20681, 20693, 20743, 20749, 20759, 20771, 20789, 20897, 20921, 20981, 21019, 21059, 21157, 21163, 21179, 21227, 21407, 21433, 21617, 21773, 21803, 21841, 22031, 22037, 22091, 22147, 22291, 22303, 22381, 22387, 22447, 22483, 22613, 22639, 22643, 22697, 22709, 22739, 22787, 22937, 23021, 23039, 23053, 23057, 23117, 23227, 23339, 23431, 23447, 23459, 23489, 23561, 23593, 23609, 23629, 23761, 23789, 23813, 23827, 23911, 23929, 24001, 24023, 24049, 24061, 24097, 24109, 24169, 24179, 24197, 24203, 24317, 24337, 24371, 24391, 24407, 24443, 24517, 24611, 24691, 24821, 24953, 24967, 25019, 25033, 25037, 25097, 25169, 25189, 25219, 25307, 25309, 25349, 25423, 25447, 25463, 25469, 25537, 25541, 25561, 25573, 25601, 25609, 25733, 25793, 25849, 25913, 25951, 26003, 26041, 26111, 26161, 26203, 26263, 26297, 26407, 26479, 26489, 26497, 26597, 26627, 26879, 26951, 26981, 27023, 27031, 27043, 27197, 27241, 27337, 27407, 27427, 27437, 27551, 27581, 27617, 27631, 27647, 27653, 27673, 27779, 27793, 27823, 27827, 27919, 28081, 28123, 28199, 28229, 28297, 28309, 28387, 28409, 28463, 28537, 28571, 28627, 28643, 28729, 28753, 28771, 28867, 28927, 28961, 29059, 29207, 29311, 29347, 29389, 29429, 29501, 29581, 29641, 29669, 29741, 29851, 30071, 30091, 30313, 30467, 30689, 30869, 30949, 31013, 31139, 31177, 31253, 31321, 31511, 31531, 31723, 31793, 31817, 31883, 31891, 31973, 32173, 32323, 32381, 32441, 32443, 32479, 32713, 32801, 33181, 33191, 33479, 33533, 33601, 33619, 33623, 33629, 33773, 33889, 34469, 34483, 34513, 34673, 34721, 34757, 34897, 35081, 35159, 35419, 35521, 35759, 35771, 35839, 36217, 36229, 36277, 36389, 36467, 36629, 36683, 36787, 36847, 36943, 36979, 37061, 37273, 37357, 37361, 37363, 37507, 37607, 38039, 38189, 38317, 38377, 38543, 38567, 38611, 38629, 38677, 38839, 39181, 39209, 39239, 39503, 39839, 39863, 39953, 40031, 40151, 40169, 40177, 40387, 40507, 40639, 40697, 40763, 40771, 40933, 40993, 41023, 41077, 41131, 41231, 41491, 41521, 41549, 41737, 41897, 41941, 41947, 42017, 42043, 42221, 42293, 42391, 42487, 42499, 42643, 42667, 42773, 42967, 43003, 43151, 43271, 43291, 43481, 43487, 43661, 43987, 44041, 44071, 44221, 44357, 44699, 45119, 45497, 45511, 45569, 45589, 45707, 45823, 45833, 45893, 46411, 46499, 46643, 46649, 46817, 47059, 47123, 47279, 47287, 47387, 47513, 47581, 47609, 47857, 47969, 48049, 48121, 48341, 48487, 48497, 48539, 48589, 48611, 48677, 48989, 49009, 49171, 49391, 49429, 49663, 49823, 49921, 49927, 49943, 50047, 50051, 50329, 50423, 50459, 50549, 50593, 50599, 50647, 50857, 51151, 51263, 51343, 51349, 51353, 51637, 51803, 51827, 51907, 51991, 52253, 52271, 52553, 52973, 53051, 53101, 53197, 53327, 53353, 53419, 53549, 53731, 53791, 54181, 54347, 54493, 54577, 54673, 54751, 54773, 54851, 54881, 55021, 55219, 55291, 55381, 55579, 55619, 55793, 55823, 56659, 56737, 56767, 56957, 57149, 57349, 57667, 57809, 58099, 58153, 58189, 58573, 58657, 58787, 58921, 58967, 59167, 59621, 59791, 60539, 60719, 60887, 61007, 61357, 61609, 61991, 62143, 62473, 62591, 62903, 63079, 63103, 63689, 63737, 63977, 64853, 64891, 64921, 64937, 65003, 65119, 65537, 65539, 65563, 65581, 65701, 66089, 66499, 66529, 66617, 66697, 66721, 67511, 67709, 67853, 67931, 67939, 67979, 68581, 68597, 68699, 68729, 68947, 69257, 69383, 69431, 69439, 69779, 70241, 70627, 70841, 71129, 71413, 71437, 71563, 71719, 73351, 73523, 73547, 73951, 73999, 74161, 74381, 74713, 74887, 75209, 75211, 75269, 75583, 75937, 75979, 76039, 76091, 76117, 76123, 76283, 76423, 76831, 77351, 77359, 77617, 77863, 77969, 78079, 78191, 78437, 78779, 79031, 79039, 79231, 79559, 79829, 79843, 79973, 80239, 80369, 80513, 80527, 80627, 80909, 81049, 81547, 81839, 81869, 82549, 82657, 82699, 82723, 82889, 83063, 83077, 83579, 83857, 83903, 84869, 85229, 85363, 86077, 86293, 86389, 86509, 86561, 87151, 88721, 88747, 88883, 89519, 89563, 89681, 89849, 90001, 90281, 90931, 91019, 91639, 92009, 92041, 92369, 92641, 92809, 92821, 93407, 93481, 93997, 94261, 94573, 94793, 95189, 95231, 95723, 95929, 96331, 96479, 96737, 96757, 96823, 96989, 97973, 98849, 99089, 99793, 100379, 100391, 100511, 100673, 101111, 101191, 101527, 101653, 101663, 101749, 102061, 102409, 102593, 103561, 104087, 104681, 104879, 105173, 105319, 105337, 105641, 105983, 106121, 106397, 107057, 107227, 108401, 109537, 109619, 110321, 111263, 111317, 111493, 111581, 111637, 112261, 112997, 113171, 113279, 113341, 113513, 113891, 114067, 114769, 115831, 115933, 116381, 116741, 117251, 118691, 119363, 120283, 121421, 123439, 123791, 124693, 124909, 125641, 126041, 126433, 127997, 128189, 128237, 128291, 128329, 128431, 128951, 129229, 129439, 129641, 129959, 131143, 131849, 132527, 134219, 134683, 134999, 135689, 136601, 136739, 136751, 136889, 137143, 137573, 138283, 138799, 139273, 140443, 141061, 142469, 143159, 143333, 143729, 145007, 145177, 145307, 146833, 147449, 148013, 148927, 149497, 149867, 150197, 150767, 150889, 152441, 152617, 152777, 153001, 154619, 154841, 155863, 156011, 156781, 156817, 157483, 157733, 158699, 158993, 159329, 161527, 162439, 163543, 163771, 165541, 168409, 168913, 168943, 170021, 170063, 170827, 172001, 174047, 175003, 175141, 175261, 178439, 179083, 179951, 179969, 180751, 182603, 182803, 183527, 183761, 183959, 184879, 185737, 186041, 186481, 187463, 188159, 188311, 189311, 190063, 192043, 193373, 193429, 193751, 193789, 193841, 194069, 194989, 195511, 196073, 197381, 198083, 198571, 200087, 200257, 201953, 202061, 203039, 203051, 206033, 207169, 207491, 207769, 208519, 209927, 210113, 210127, 210209, 210437, 211933, 211969, 212593, 213091, 213481, 213589, 215447, 218117, 218599, 221171, 221581, 221623, 222389, 224921, 225611, 225809, 226217, 229153, 229597, 231241, 231607, 232091, 232987, 233341, 236507, 236783, 239597, 241141, 241951, 244003, 244877, 245899, 247141, 251677, 252691, 254491, 254747, 256603, 257879, 262583, 263129, 264553, 269189, 271177, 273047, 274019, 274723, 275897, 276487, 277223, 281927, 282691, 283447, 284701, 287219, 288817, 290141, 291103, 292577, 293197, 296287, 296921, 297023, 297601, 300569, 301403, 303469, 304961, 305353, 306239, 311677, 316571, 320941, 326189, 329101, 330427, 330859, 330887, 336533, 336577, 338777, 338993, 339799, 342347, 345551, 346793, 347731, 348253, 348731, 350719, 350989, 351919, 354911, 358079, 359783, 361091, 361223, 364027, 368911, 371071, 372497, 376793, 380327, 387253, 389927, 390211, 398059, 398543, 401839, 402559, 408623, 421559, 432449, 432713, 433877, 434783, 436741, 437977, 438439, 443059, 443867, 446279, 447107, 449117, 471749, 473867, 482717, 484301, 488627, 499507, 502681, 510031, 522811, 524527, 529649, 542797, 543637, 553873, 559201, 560137, 561083, 564133, 569263, 569729, 572879, 577007, 589241, 604529, 613441, 618619, 620663, 626323, 626341, 626599, 628363, 631361, 632447, 633271, 634703, 641491, 647033, 652243, 653267, 654107, 665113, 684109, 685021, 704303, 709879, 712493, 727061, 744817, 752299, 757433, 768983, 779111, 805933, 816271, 816691, 822431, 832277, 835391, 847129, 847727, 852211, 854033, 869249, 876199, 878567, 882173, 901063, 908731, 923653, 934291, 958289, 958439, 971977, 972029, 994793, 1001401, 1072301, 1079779, 1082087, 1082387, 1084331, 1086199, 1086611, 1108801, 1124087, 1175857, 1217977, 1260577, 1264763, 1316831, 1326551, 1381313, 1393027, 1401167, 1435339, 1439401, 1507091, 1519807, 1538267, 1564877, 1598827, 1604243, 1638209, 1650137, 1665803, 1701589, 1717363, 1760203, 1822427, 1825379, 1833763, 1851337, 1858433, 1889617, 1896263, 1957937, 2050261, 2077021, 2168473, 2178263, 2187973, 2198003, 2207017, 2239049, 2246581, 2302661, 2308181, 2372141, 2388901, 2398001, 2400869, 2421283, 2455679, 2617067, 2678167, 2734133, 2757851, 2860787, 2976409, 2990551, 3224453, 3326593, 3388171, 3388849, 3509069, 3546451, 3623821, 3676643, 3885499, 4142689, 4366303, 4370789, 4578037, 4636559, 4862911, 4921127, 4991303, 5076949, 5416303, 5558753, 5738113, 5780297, 6832003, 7052429, 7128581, 8479057, 8652781, 9323683, 9337121, 11048773, 12950461, 13189321, 18846493, 47777173, 905559407]

/-- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-! Bounded proof chunks with explicit previously proved state boundaries.
The holes pattern follows @aroth01 #42246 and the credited submission #43638. -/
/-- Bounded exhaustive search; every accepting leaf is an exact contradiction. -/
def chunkSearch (holes : List (List ℕ × List ℕ × ℕ)) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if (X, Y, N) ∈ holes then true
      else if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && chunkSearch holes fuel X Y N'
        else decide (N ∉ X) && chunkSearch holes fuel (N :: X) Y N && chunkSearch holes fuel X (N :: Y) N

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      chunkSearch holes fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [chunkSearch] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hstep : winOk X Y factors N (advance X Y N) = true ∧
            chunkSearch holes fuel X Y (advance X Y N) = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact chunk_sound C holes hh fuel X Y (advance X Y N) hstep.2 (extend C hs hstep.1)
      · have hstep : (N ∉ X ∧ chunkSearch holes fuel (N :: X) Y N = true) ∧
            chunkSearch holes fuel X (N :: Y) N = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N hstep.1.2 (incl hs hy hstep.1.1)
        · exact chunk_sound C holes hh fuel X (N :: Y) N hstep.2 (excl hs hy)


-- Chunk 0: 24782 search states, depth 98.
private def chunkX0 : List ℕ := [43, 31, 19, 13, 11, 7, 5]
private def chunkY0 : List ℕ := [1663, 1487, 1481, 1117, 1031, 991, 911, 743, 607, 383, 311, 257, 227, 191, 151, 127, 113, 103, 61, 47, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked0 : chunkSearch [] 256 chunkX0 chunkY0 1823 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 1823 → False := by
  apply chunk_sound C [] ?_ 256 chunkX0 chunkY0 1823 chunkChecked0
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 1: 15965 search states, depth 90.
private def chunkX1 : List ℕ := [607, 47, 31, 19, 13, 11, 7, 5]
private def chunkY1 : List ℕ := [751, 571, 151, 127, 103, 61, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked1 : chunkSearch [] 256 chunkX1 chunkY1 991 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 991 → False := by
  apply chunk_sound C [] ?_ 256 chunkX1 chunkY1 991 chunkChecked1
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 2: 18276 search states, depth 84.
private def chunkX2 : List ℕ := [1951, 151, 61, 31, 19, 13, 11, 7, 5]
private def chunkY2 : List ℕ := [2287, 2111, 1811, 1663, 857, 571, 487, 383, 311, 263, 191, 131, 127, 113, 103, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked2 : chunkSearch [] 256 chunkX2 chunkY2 3623 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 3623 → False := by
  apply chunk_sound C [] ?_ 256 chunkX2 chunkY2 3623 chunkChecked2
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 3: 17838 search states, depth 95.
private def chunkX3 : List ℕ := [151, 61, 31, 19, 13, 11, 7, 5]
private def chunkY3 : List ℕ := [857, 571, 487, 383, 311, 263, 191, 131, 127, 113, 103, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked3 : chunkSearch [(chunkX2, chunkY2, 3623)] 256 chunkX3 chunkY3 1663 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 1663 → False := by
  apply chunk_sound C [(chunkX2, chunkY2, 3623)] ?_ 256 chunkX3 chunkY3 1663 chunkChecked3
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill2 C

-- Chunk 4: 15794 search states, depth 89.
private def chunkX4 : List ℕ := [8191, 1951, 607, 191, 61, 31, 19, 13, 11, 7, 5]
private def chunkY4 : List ℕ := [9931, 9151, 4201, 2287, 1663, 1213, 571, 487, 151, 131, 127, 113, 103, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked4 : chunkSearch [] 256 chunkX4 chunkY4 15607 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 15607 → False := by
  apply chunk_sound C [] ?_ 256 chunkX4 chunkY4 15607 chunkChecked4
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 5: 15190 search states, depth 97.
private def chunkX5 : List ℕ := [1531, 607, 487, 383, 61, 31, 19, 13, 11, 7, 5]
private def chunkY5 : List ℕ := [1213, 571, 311, 263, 227, 191, 151, 131, 127, 113, 103, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked5 : chunkSearch [] 256 chunkX5 chunkY5 1663 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 1663 → False := by
  apply chunk_sound C [] ?_ 256 chunkX5 chunkY5 1663 chunkChecked5
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 6: 17052 search states, depth 89.
private def chunkX6 : List ℕ := [383, 61, 31, 19, 13, 11, 7, 5]
private def chunkY6 : List ℕ := [311, 263, 227, 191, 151, 131, 127, 113, 103, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked6 : chunkSearch [(chunkX5, chunkY5, 1663)] 256 chunkX6 chunkY6 487 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 487 → False := by
  apply chunk_sound C [(chunkX5, chunkY5, 1663)] ?_ 256 chunkX6 chunkY6 487 chunkChecked6
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill5 C

-- Chunk 7: 18818 search states, depth 115.
private def chunkX7 : List ℕ := [61, 31, 19, 13, 11, 7, 5]
private def chunkY7 : List ℕ := [151, 131, 127, 113, 103, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked7 : chunkSearch [(chunkX4, chunkY4, 15607), (chunkX6, chunkY6, 487)] 256 chunkX7 chunkY7 191 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 191 → False := by
  apply chunk_sound C [(chunkX4, chunkY4, 15607), (chunkX6, chunkY6, 487)] ?_ 256 chunkX7 chunkY7 191 chunkChecked7
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill4 C
  · exact chunkKill6 C

-- Chunk 8: 15819 search states, depth 85.
private def chunkX8 : List ℕ := [8191, 7927, 1213, 991, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY8 : List ℕ := [98047, 33703, 26161, 18127, 16381, 13183, 1531, 823, 263, 227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked8 : chunkSearch [] 256 chunkX8 chunkY8 131071 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 131071 → False := by
  apply chunk_sound C [] ?_ 256 chunkX8 chunkY8 131071 chunkChecked8
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 9: 15038 search states, depth 98.
private def chunkX9 : List ℕ := [1048447, 524287, 131071, 8191, 6121, 3061, 1531, 1213, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY9 : List ℕ := [7746217, 6618127, 6539263, 5722111, 5586943, 4813183, 4194271, 2096893, 1654531, 1554733, 1518007, 1048573, 783487, 408703, 379501, 349183, 308101, 300823, 290047, 262111, 253951, 210943, 63487, 26161, 18127, 16381, 13183, 12241, 7873, 3967, 991, 823, 263, 227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked9 : chunkSearch [] 256 chunkX9 chunkY9 8126401 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 8126401 → False := by
  apply chunk_sound C [] ?_ 256 chunkX9 chunkY9 8126401 chunkChecked9
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 10: 22614 search states, depth 119.
private def chunkX10 : List ℕ := [524287, 131071, 8191, 6121, 3061, 1531, 1213, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY10 : List ℕ := [1048447, 783487, 408703, 379501, 349183, 308101, 300823, 290047, 262111, 253951, 210943, 63487, 26161, 18127, 16381, 13183, 12241, 7873, 3967, 991, 823, 263, 227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked10 : chunkSearch [] 256 chunkX10 chunkY10 1048573 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 1048573 → False := by
  apply chunk_sound C [] ?_ 256 chunkX10 chunkY10 1048573 chunkChecked10
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 11: 16141 search states, depth 63.
private def chunkX11 : List ℕ := [8191, 6121, 3061, 1531, 1213, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY11 : List ℕ := [210943, 131071, 63487, 26161, 18127, 16381, 13183, 12241, 7873, 3967, 991, 823, 263, 227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked11 : chunkSearch [] 256 chunkX11 chunkY11 253951 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 253951 → False := by
  apply chunk_sound C [] ?_ 256 chunkX11 chunkY11 253951 chunkChecked11
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 12: 17255 search states, depth 113.
private def chunkX12 : List ℕ := [8191, 6121, 3061, 1531, 1213, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY12 : List ℕ := [63487, 26161, 18127, 16381, 13183, 12241, 7873, 3967, 991, 823, 263, 227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked12 : chunkSearch [(chunkX9, chunkY9, 8126401), (chunkX10, chunkY10, 1048573), (chunkX11, chunkY11, 253951)] 256 chunkX12 chunkY12 131071 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 131071 → False := by
  apply chunk_sound C [(chunkX9, chunkY9, 8126401), (chunkX10, chunkY10, 1048573), (chunkX11, chunkY11, 253951)] ?_ 256 chunkX12 chunkY12 131071 chunkChecked12
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill9 C
  · exact chunkKill10 C
  · exact chunkKill11 C

-- Chunk 13: 22733 search states, depth 91.
private def chunkX13 : List ℕ := [1531, 1213, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY13 : List ℕ := [991, 823, 263, 227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked13 : chunkSearch [(chunkX12, chunkY12, 131071)] 256 chunkX13 chunkY13 3061 = true := by
  decide +kernel
private theorem chunkKill13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX13 chunkY13 3061 → False := by
  apply chunk_sound C [(chunkX12, chunkY12, 131071)] ?_ 256 chunkX13 chunkY13 3061 chunkChecked13
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill12 C

-- Chunk 14: 25813 search states, depth 106.
private def chunkX14 : List ℕ := [607, 383, 127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY14 : List ℕ := [263, 227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked14 : chunkSearch [(chunkX8, chunkY8, 131071), (chunkX13, chunkY13, 3061)] 256 chunkX14 chunkY14 823 = true := by
  decide +kernel
private theorem chunkKill14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX14 chunkY14 823 → False := by
  apply chunk_sound C [(chunkX8, chunkY8, 131071), (chunkX13, chunkY13, 3061)] ?_ 256 chunkX14 chunkY14 823 chunkChecked14
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill8 C
  · exact chunkKill13 C

-- Chunk 15: 21592 search states, depth 106.
private def chunkX15 : List ℕ := [127, 103, 31, 19, 13, 11, 7, 5]
private def chunkY15 : List ℕ := [227, 191, 151, 131, 113, 61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked15 : chunkSearch [(chunkX14, chunkY14, 823)] 256 chunkX15 chunkY15 263 = true := by
  decide +kernel
private theorem chunkKill15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX15 chunkY15 263 → False := by
  apply chunk_sound C [(chunkX14, chunkY14, 823)] ?_ 256 chunkX15 chunkY15 263 chunkChecked15
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill14 C

-- Chunk 16: 16789 search states, depth 114.
private def chunkX16 : List ℕ := [31, 19, 13, 11, 7, 5]
private def chunkY16 : List ℕ := [61, 47, 43, 37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked16 : chunkSearch [(chunkX15, chunkY15, 263)] 256 chunkX16 chunkY16 103 = true := by
  decide +kernel
private theorem chunkKill16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX16 chunkY16 103 → False := by
  apply chunk_sound C [(chunkX15, chunkY15, 263)] ?_ 256 chunkX16 chunkY16 103 chunkChecked16
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill15 C

-- Chunk 17: 15417 search states, depth 172.
private def chunkX17 : List ℕ := [31, 19, 13, 11, 7, 5]
private def chunkY17 : List ℕ := [37, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked17 : chunkSearch [(chunkX0, chunkY0, 1823), (chunkX1, chunkY1, 991), (chunkX3, chunkY3, 1663), (chunkX7, chunkY7, 191), (chunkX16, chunkY16, 103)] 256 chunkX17 chunkY17 43 = true := by
  decide +kernel
private theorem chunkKill17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX17 chunkY17 43 → False := by
  apply chunk_sound C [(chunkX0, chunkY0, 1823), (chunkX1, chunkY1, 991), (chunkX3, chunkY3, 1663), (chunkX7, chunkY7, 191), (chunkX16, chunkY16, 103)] ?_ 256 chunkX17 chunkY17 43 chunkChecked17
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill0 C
  · exact chunkKill1 C
  · exact chunkKill3 C
  · exact chunkKill7 C
  · exact chunkKill16 C

-- Chunk 18: 15216 search states, depth 113.
private def chunkX18 : List ℕ := [79, 61, 47, 43, 31, 13, 11, 7, 5]
private def chunkY18 : List ℕ := [631, 487, 157, 127, 103, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked18 : chunkSearch [] 256 chunkX18 chunkY18 751 = true := by
  decide +kernel
private theorem chunkKill18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX18 chunkY18 751 → False := by
  apply chunk_sound C [] ?_ 256 chunkX18 chunkY18 751 chunkChecked18
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 19: 16440 search states, depth 98.
private def chunkX19 : List ℕ := [61, 47, 43, 31, 13, 11, 7, 5]
private def chunkY19 : List ℕ := [29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked19 : chunkSearch [(chunkX18, chunkY18, 751)] 256 chunkX19 chunkY19 79 = true := by
  decide +kernel
private theorem chunkKill19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX19 chunkY19 79 → False := by
  apply chunk_sound C [(chunkX18, chunkY18, 751)] ?_ 256 chunkX19 chunkY19 79 chunkChecked19
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill18 C

-- Chunk 20: 15997 search states, depth 119.
private def chunkX20 : List ℕ := [127, 103, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY20 : List ℕ := [823, 751, 631, 157, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked20 : chunkSearch [] 256 chunkX20 chunkY20 991 = true := by
  decide +kernel
private theorem chunkKill20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX20 chunkY20 991 → False := by
  apply chunk_sound C [] ?_ 256 chunkX20 chunkY20 991 chunkChecked20
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 21: 16854 search states, depth 103.
private def chunkX21 : List ℕ := [524287, 524221, 262111, 131071, 8191, 991, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY21 : List ℕ := [625663, 567943, 420367, 349933, 340903, 318007, 107671, 71551, 40063, 39103, 16381, 7927, 5503, 3301, 2503, 1663, 1117, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked21 : chunkSearch [] 256 chunkX21 chunkY21 699007 = true := by
  decide +kernel
private theorem chunkKill21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX21 chunkY21 699007 → False := by
  apply chunk_sound C [] ?_ 256 chunkX21 chunkY21 699007 chunkChecked21
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 22: 23212 search states, depth 81.
private def chunkX22 : List ℕ := [131071, 8191, 991, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY22 : List ℕ := [107671, 71551, 40063, 39103, 16381, 7927, 5503, 3301, 2503, 1663, 1117, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked22 : chunkSearch [(chunkX21, chunkY21, 699007)] 256 chunkX22 chunkY22 262111 = true := by
  decide +kernel
private theorem chunkKill22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX22 chunkY22 262111 → False := by
  apply chunk_sound C [(chunkX21, chunkY21, 699007)] ?_ 256 chunkX22 chunkY22 262111 chunkChecked22
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill21 C

-- Chunk 23: 16243 search states, depth 74.
private def chunkX23 : List ℕ := [8191, 2503, 1663, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY23 : List ℕ := [23311, 20023, 16381, 10663, 7873, 5827, 5503, 3967, 1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked23 : chunkSearch [] 256 chunkX23 chunkY23 63487 = true := by
  decide +kernel
private theorem chunkKill23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX23 chunkY23 63487 → False := by
  apply chunk_sound C [] ?_ 256 chunkX23 chunkY23 63487 chunkChecked23
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 24: 16095 search states, depth 91.
private def chunkX24 : List ℕ := [1663, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY24 : List ℕ := [1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked24 : chunkSearch [(chunkX23, chunkY23, 63487)] 256 chunkX24 chunkY24 2503 = true := by
  decide +kernel
private theorem chunkKill24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX24 chunkY24 2503 → False := by
  apply chunk_sound C [(chunkX23, chunkY23, 63487)] ?_ 256 chunkX24 chunkY24 2503 chunkChecked24
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill23 C

-- Chunk 25: 15538 search states, depth 95.
private def chunkX25 : List ℕ := [8191, 3967, 3301, 2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY25 : List ℕ := [16381, 7933, 5503, 1663, 1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked25 : chunkSearch [] 256 chunkX25 chunkY25 20023 = true := by
  decide +kernel
private theorem chunkKill25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX25 chunkY25 20023 → False := by
  apply chunk_sound C [] ?_ 256 chunkX25 chunkY25 20023 chunkChecked25
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 26: 15001 search states, depth 97.
private def chunkX26 : List ℕ := [160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY26 : List ℕ := [63463, 39103, 16381, 3301, 1663, 1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked26 : chunkSearch [] 256 chunkX26 chunkY26 262111 = true := by
  decide +kernel
private theorem chunkKill26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX26 chunkY26 262111 → False := by
  apply chunk_sound C [] ?_ 256 chunkX26 chunkY26 262111 chunkChecked26
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 27: 17324 search states, depth 117.
private def chunkX27 : List ℕ := [524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY27 : List ℕ := [160183, 63463, 39103, 16381, 3301, 1663, 1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked27 : chunkSearch [] 256 chunkX27 chunkY27 524287 = true := by
  decide +kernel
private theorem chunkKill27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX27 chunkY27 524287 → False := by
  apply chunk_sound C [] ?_ 256 chunkX27 chunkY27 524287 chunkChecked27
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 28: 16329 search states, depth 66.
private def chunkX28 : List ℕ := [262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY28 : List ℕ := [524221, 160183, 63463, 39103, 16381, 3301, 1663, 1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked28 : chunkSearch [] 256 chunkX28 chunkY28 524287 = true := by
  decide +kernel
private theorem chunkKill28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX28 chunkY28 524287 → False := by
  apply chunk_sound C [] ?_ 256 chunkX28 chunkY28 524287 chunkChecked28
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 29: 22434 search states, depth 76.
private def chunkX29 : List ℕ := [20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY29 : List ℕ := [63463, 39103, 16381, 3301, 1663, 1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked29 : chunkSearch [(chunkX26, chunkY26, 262111), (chunkX27, chunkY27, 524287), (chunkX28, chunkY28, 524287)] 256 chunkX29 chunkY29 131071 = true := by
  decide +kernel
private theorem chunkKill29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX29 chunkY29 131071 → False := by
  apply chunk_sound C [(chunkX26, chunkY26, 262111), (chunkX27, chunkY27, 524287), (chunkX28, chunkY28, 524287)] ?_ 256 chunkX29 chunkY29 131071 chunkChecked29
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill26 C
  · exact chunkKill27 C
  · exact chunkKill28 C

-- Chunk 30: 20239 search states, depth 81.
private def chunkX30 : List ℕ := [2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY30 : List ℕ := [1663, 1117, 991, 751, 103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked30 : chunkSearch [(chunkX25, chunkY25, 20023), (chunkX29, chunkY29, 131071)] 256 chunkX30 chunkY30 3301 = true := by
  decide +kernel
private theorem chunkKill30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX30 chunkY30 3301 → False := by
  apply chunk_sound C [(chunkX25, chunkY25, 20023), (chunkX29, chunkY29, 131071)] ?_ 256 chunkX30 chunkY30 3301 chunkChecked30
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill25 C
  · exact chunkKill29 C

-- Chunk 31: 15841 search states, depth 123.
private def chunkX31 : List ℕ := [157, 127, 79, 47, 43, 31, 13, 11, 7, 5]
private def chunkY31 : List ℕ := [103, 61, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked31 : chunkSearch [(chunkX22, chunkY22, 262111), (chunkX24, chunkY24, 2503), (chunkX30, chunkY30, 3301)] 256 chunkX31 chunkY31 313 = true := by
  decide +kernel
private theorem chunkKill31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX31 chunkY31 313 → False := by
  apply chunk_sound C [(chunkX22, chunkY22, 262111), (chunkX24, chunkY24, 2503), (chunkX30, chunkY30, 3301)] ?_ 256 chunkX31 chunkY31 313 chunkChecked31
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill22 C
  · exact chunkKill24 C
  · exact chunkKill30 C

-- Chunk 32: 15078 search states, depth 94.
private def chunkX32 : List ℕ := [1531, 487, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY32 : List ℕ := [823, 631, 257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked32 : chunkSearch [] 256 chunkX32 chunkY32 3061 = true := by
  decide +kernel
private theorem chunkKill32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX32 chunkY32 3061 → False := by
  apply chunk_sound C [] ?_ 256 chunkX32 chunkY32 3061 chunkChecked32
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 33: 15381 search states, depth 89.
private def chunkX33 : List ℕ := [8191, 3061, 1951, 1531, 631, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY33 : List ℕ := [26161, 16381, 15607, 13183, 6121, 5503, 823, 487, 257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked33 : chunkSearch [] 256 chunkX33 chunkY33 131071 = true := by
  decide +kernel
private theorem chunkKill33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX33 chunkY33 131071 → False := by
  apply chunk_sound C [] ?_ 256 chunkX33 chunkY33 131071 chunkChecked33
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 34: 15189 search states, depth 108.
private def chunkX34 : List ℕ := [15607, 13183, 8191, 5503, 1951, 1531, 631, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY34 : List ℕ := [48991, 16381, 3061, 823, 487, 257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked34 : chunkSearch [] 256 chunkX34 chunkY34 131071 = true := by
  decide +kernel
private theorem chunkKill34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX34 chunkY34 131071 → False := by
  apply chunk_sound C [] ?_ 256 chunkX34 chunkY34 131071 chunkChecked34
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 35: 15005 search states, depth 98.
private def chunkX35 : List ℕ := [1951, 1531, 631, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY35 : List ℕ := [823, 487, 257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked35 : chunkSearch [(chunkX33, chunkY33, 131071), (chunkX34, chunkY34, 131071)] 256 chunkX35 chunkY35 3061 = true := by
  decide +kernel
private theorem chunkKill35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX35 chunkY35 3061 → False := by
  apply chunk_sound C [(chunkX33, chunkY33, 131071), (chunkX34, chunkY34, 131071)] ?_ 256 chunkX35 chunkY35 3061 chunkChecked35
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill33 C
  · exact chunkKill34 C

-- Chunk 36: 16861 search states, depth 81.
private def chunkX36 : List ℕ := [13183, 12241, 8191, 6121, 5503, 3061, 1531, 631, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY36 : List ℕ := [31231, 24481, 16381, 15493, 1951, 823, 487, 257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked36 : chunkSearch [] 256 chunkX36 chunkY36 97927 = true := by
  decide +kernel
private theorem chunkKill36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX36 chunkY36 97927 → False := by
  apply chunk_sound C [] ?_ 256 chunkX36 chunkY36 97927 chunkChecked36
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 37: 16758 search states, depth 75.
private def chunkX37 : List ℕ := [131071, 16381, 15607, 12241, 8191, 6121, 3061, 1951, 1531, 823, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY37 : List ℕ := [283111, 97927, 80263, 24481, 10111, 6793, 5503, 631, 487, 257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked37 : chunkSearch [] 256 chunkX37 chunkY37 391711 = true := by
  decide +kernel
private theorem chunkKill37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX37 chunkY37 391711 → False := by
  apply chunk_sound C [] ?_ 256 chunkX37 chunkY37 391711 chunkChecked37
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 38: 26620 search states, depth 111.
private def chunkX38 : List ℕ := [3061, 1951, 1531, 823, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY38 : List ℕ := [631, 487, 257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked38 : chunkSearch [(chunkX37, chunkY37, 391711)] 256 chunkX38 chunkY38 5503 = true := by
  decide +kernel
private theorem chunkKill38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX38 chunkY38 5503 → False := by
  apply chunk_sound C [(chunkX37, chunkY37, 391711)] ?_ 256 chunkX38 chunkY38 5503 chunkChecked38
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill37 C

-- Chunk 39: 15081 search states, depth 100.
private def chunkX39 : List ℕ := [127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY39 : List ℕ := [257, 191, 157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked39 : chunkSearch [(chunkX32, chunkY32, 3061), (chunkX35, chunkY35, 3061), (chunkX36, chunkY36, 97927), (chunkX38, chunkY38, 5503)] 256 chunkX39 chunkY39 383 = true := by
  decide +kernel
private theorem chunkKill39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX39 chunkY39 383 → False := by
  apply chunk_sound C [(chunkX32, chunkY32, 3061), (chunkX35, chunkY35, 3061), (chunkX36, chunkY36, 97927), (chunkX38, chunkY38, 5503)] ?_ 256 chunkX39 chunkY39 383 chunkChecked39
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill32 C
  · exact chunkKill35 C
  · exact chunkKill36 C
  · exact chunkKill38 C

-- Chunk 40: 16051 search states, depth 114.
private def chunkX40 : List ℕ := [127, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY40 : List ℕ := [157, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked40 : chunkSearch [(chunkX39, chunkY39, 383)] 256 chunkX40 chunkY40 191 = true := by
  decide +kernel
private theorem chunkKill40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX40 chunkY40 191 → False := by
  apply chunk_sound C [(chunkX39, chunkY39, 383)] ?_ 256 chunkX40 chunkY40 191 chunkChecked40
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill39 C

-- Chunk 41: 20420 search states, depth 105.
private def chunkX41 : List ℕ := [2503, 1531, 383, 313, 157, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY41 : List ℕ := [1951, 823, 487, 257, 191, 127, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked41 : chunkSearch [] 256 chunkX41 chunkY41 3061 = true := by
  decide +kernel
private theorem chunkKill41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX41 chunkY41 3061 → False := by
  apply chunk_sound C [] ?_ 256 chunkX41 chunkY41 3061 chunkChecked41
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 42: 24379 search states, depth 105.
private def chunkX42 : List ℕ := [1531, 383, 313, 157, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY42 : List ℕ := [823, 487, 257, 191, 127, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked42 : chunkSearch [(chunkX41, chunkY41, 3061)] 256 chunkX42 chunkY42 1951 = true := by
  decide +kernel
private theorem chunkKill42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX42 chunkY42 1951 → False := by
  apply chunk_sound C [(chunkX41, chunkY41, 3061)] ?_ 256 chunkX42 chunkY42 1951 chunkChecked42
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill41 C

-- Chunk 43: 18356 search states, depth 99.
private def chunkX43 : List ℕ := [2503, 823, 487, 313, 157, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY43 : List ℕ := [4937, 4127, 2063, 1877, 1031, 617, 383, 257, 191, 127, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked43 : chunkSearch [] 256 chunkX43 chunkY43 5503 = true := by
  decide +kernel
private theorem chunkKill43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX43 chunkY43 5503 → False := by
  apply chunk_sound C [] ?_ 256 chunkX43 chunkY43 5503 chunkChecked43
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 44: 18518 search states, depth 92.
private def chunkX44 : List ℕ := [157, 103, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY44 : List ℕ := [257, 191, 127, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked44 : chunkSearch [(chunkX42, chunkY42, 1951), (chunkX43, chunkY43, 5503)] 256 chunkX44 chunkY44 313 = true := by
  decide +kernel
private theorem chunkKill44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX44 chunkY44 313 → False := by
  apply chunk_sound C [(chunkX42, chunkY42, 1951), (chunkX43, chunkY43, 5503)] ?_ 256 chunkX44 chunkY44 313 chunkChecked44
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill42 C
  · exact chunkKill43 C

-- Chunk 45: 16684 search states, depth 89.
private def chunkX45 : List ℕ := [262111, 131071, 15607, 8191, 1951, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY45 : List ℕ := [349933, 318007, 107671, 71551, 40063, 39727, 16381, 9931, 5503, 3301, 2503, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked45 : chunkSearch [] 256 chunkX45 chunkY45 388111 = true := by
  decide +kernel
private theorem chunkKill45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX45 chunkY45 388111 → False := by
  apply chunk_sound C [] ?_ 256 chunkX45 chunkY45 388111 chunkChecked45
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 46: 23186 search states, depth 93.
private def chunkX46 : List ℕ := [8191, 1951, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY46 : List ℕ := [9931, 5503, 3301, 2503, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked46 : chunkSearch [(chunkX45, chunkY45, 388111)] 256 chunkX46 chunkY46 15607 = true := by
  decide +kernel
private theorem chunkKill46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX46 chunkY46 15607 → False := by
  apply chunk_sound C [(chunkX45, chunkY45, 388111)] ?_ 256 chunkX46 chunkY46 15607 chunkChecked46
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill45 C

-- Chunk 47: 16802 search states, depth 97.
private def chunkX47 : List ℕ := [524287, 524221, 262111, 131071, 8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY47 : List ℕ := [2542591, 2289247, 1397761, 1261363, 1221463, 1048573, 805687, 572311, 499711, 388111, 101503, 39727, 31231, 20023, 16381, 15493, 9931, 6343, 3301, 1951, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked47 : chunkSearch [] 256 chunkX47 chunkY47 4194271 = true := by
  decide +kernel
private theorem chunkKill47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX47 chunkY47 4194271 → False := by
  apply chunk_sound C [] ?_ 256 chunkX47 chunkY47 4194271 chunkChecked47
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 48: 15860 search states, depth 102.
private def chunkX48 : List ℕ := [262111, 131071, 8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY48 : List ℕ := [388111, 101503, 39727, 31231, 20023, 16381, 15493, 9931, 6343, 3301, 1951, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked48 : chunkSearch [(chunkX47, chunkY47, 4194271)] 256 chunkX48 chunkY48 499711 = true := by
  decide +kernel
private theorem chunkKill48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX48 chunkY48 499711 → False := by
  apply chunk_sound C [(chunkX47, chunkY47, 4194271)] ?_ 256 chunkX48 chunkY48 499711 chunkChecked48
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill47 C

-- Chunk 49: 17555 search states, depth 82.
private def chunkX49 : List ℕ := [524287, 499711, 388111, 131071, 8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY49 : List ℕ := [776221, 572311, 262111, 101503, 39727, 31231, 20023, 16381, 15493, 9931, 6343, 3301, 1951, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked49 : chunkSearch [] 256 chunkX49 chunkY49 851863 = true := by
  decide +kernel
private theorem chunkKill49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX49 chunkY49 851863 → False := by
  apply chunk_sound C [] ?_ 256 chunkX49 chunkY49 851863 chunkChecked49
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 50: 16355 search states, depth 110.
private def chunkX50 : List ℕ := [1048447, 776221, 524287, 388111, 131071, 8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY50 : List ℕ := [851863, 572311, 499711, 262111, 101503, 39727, 31231, 20023, 16381, 15493, 9931, 6343, 3301, 1951, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked50 : chunkSearch [] 256 chunkX50 chunkY50 1048573 = true := by
  decide +kernel
private theorem chunkKill50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX50 chunkY50 1048573 → False := by
  apply chunk_sound C [] ?_ 256 chunkX50 chunkY50 1048573 chunkChecked50
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 51: 17231 search states, depth 73.
private def chunkX51 : List ℕ := [524287, 388111, 131071, 8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY51 : List ℕ := [499711, 262111, 101503, 39727, 31231, 20023, 16381, 15493, 9931, 6343, 3301, 1951, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked51 : chunkSearch [(chunkX50, chunkY50, 1048573)] 256 chunkX51 chunkY51 572311 = true := by
  decide +kernel
private theorem chunkKill51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX51 chunkY51 572311 → False := by
  apply chunk_sound C [(chunkX50, chunkY50, 1048573)] ?_ 256 chunkX51 chunkY51 572311 chunkChecked51
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill50 C

-- Chunk 52: 15984 search states, depth 103.
private def chunkX52 : List ℕ := [8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY52 : List ℕ := [101503, 39727, 31231, 20023, 16381, 15493, 9931, 6343, 3301, 1951, 1663, 1117, 487, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked52 : chunkSearch [(chunkX48, chunkY48, 499711), (chunkX49, chunkY49, 851863), (chunkX51, chunkY51, 572311)] 256 chunkX52 chunkY52 131071 = true := by
  decide +kernel
private theorem chunkKill52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX52 chunkY52 131071 → False := by
  apply chunk_sound C [(chunkX48, chunkY48, 499711), (chunkX49, chunkY49, 851863), (chunkX51, chunkY51, 572311)] ?_ 256 chunkX52 chunkY52 131071 chunkChecked52
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill48 C
  · exact chunkKill49 C
  · exact chunkKill51 C

-- Chunk 53: 15443 search states, depth 91.
private def chunkX53 : List ℕ := [2503, 1531, 487, 383, 313, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY53 : List ℕ := [3301, 3061, 1663, 1117, 311, 257, 191, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked53 : chunkSearch [] 256 chunkX53 chunkY53 5503 = true := by
  decide +kernel
private theorem chunkKill53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX53 chunkY53 5503 → False := by
  apply chunk_sound C [] ?_ 256 chunkX53 chunkY53 5503 chunkChecked53
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 54: 18018 search states, depth 93.
private def chunkX54 : List ℕ := [524287, 524221, 262111, 131071, 8191, 6121, 3061, 1531, 487, 383, 313, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY54 : List ℕ := [699007, 567943, 349933, 318007, 202591, 107671, 71551, 50647, 40063, 16381, 15583, 12241, 5503, 3301, 2503, 1663, 1117, 311, 257, 191, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked54 : chunkSearch [] 256 chunkX54 chunkY54 783487 = true := by
  decide +kernel
private theorem chunkKill54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX54 chunkY54 783487 → False := by
  apply chunk_sound C [] ?_ 256 chunkX54 chunkY54 783487 chunkChecked54
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 55: 15562 search states, depth 89.
private def chunkX55 : List ℕ := [131071, 8191, 6121, 3061, 1531, 487, 383, 313, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY55 : List ℕ := [202591, 107671, 71551, 50647, 40063, 16381, 15583, 12241, 5503, 3301, 2503, 1663, 1117, 311, 257, 191, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked55 : chunkSearch [(chunkX54, chunkY54, 783487)] 256 chunkX55 chunkY55 262111 = true := by
  decide +kernel
private theorem chunkKill55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX55 chunkY55 262111 → False := by
  apply chunk_sound C [(chunkX54, chunkY54, 783487)] ?_ 256 chunkX55 chunkY55 262111 chunkChecked55
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill54 C

-- Chunk 56: 17015 search states, depth 119.
private def chunkX56 : List ℕ := [1531, 487, 383, 313, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY56 : List ℕ := [2503, 1663, 1117, 311, 257, 191, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked56 : chunkSearch [(chunkX55, chunkY55, 262111)] 256 chunkX56 chunkY56 3061 = true := by
  decide +kernel
private theorem chunkKill56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX56 chunkY56 3061 → False := by
  apply chunk_sound C [(chunkX55, chunkY55, 262111)] ?_ 256 chunkX56 chunkY56 3061 chunkChecked56
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill55 C

-- Chunk 57: 28489 search states, depth 95.
private def chunkX57 : List ℕ := [157, 127, 79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY57 : List ℕ := [191, 103, 59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked57 : chunkSearch [(chunkX53, chunkY53, 5503), (chunkX56, chunkY56, 3061)] 256 chunkX57 chunkY57 257 = true := by
  decide +kernel
private theorem chunkKill57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX57 chunkY57 257 → False := by
  apply chunk_sound C [(chunkX53, chunkY53, 5503), (chunkX56, chunkY56, 3061)] ?_ 256 chunkX57 chunkY57 257 chunkChecked57
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill53 C
  · exact chunkKill56 C

-- Chunk 58: 20568 search states, depth 101.
private def chunkX58 : List ℕ := [79, 61, 43, 31, 13, 11, 7, 5]
private def chunkY58 : List ℕ := [59, 47, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked58 : chunkSearch [(chunkX40, chunkY40, 191), (chunkX44, chunkY44, 313), (chunkX46, chunkY46, 15607), (chunkX52, chunkY52, 131071), (chunkX57, chunkY57, 257)] 256 chunkX58 chunkY58 103 = true := by
  decide +kernel
private theorem chunkKill58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX58 chunkY58 103 → False := by
  apply chunk_sound C [(chunkX40, chunkY40, 191), (chunkX44, chunkY44, 313), (chunkX46, chunkY46, 15607), (chunkX52, chunkY52, 131071), (chunkX57, chunkY57, 257)] ?_ 256 chunkX58 chunkY58 103 chunkChecked58
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill40 C
  · exact chunkKill44 C
  · exact chunkKill46 C
  · exact chunkKill52 C
  · exact chunkKill57 C

-- Chunk 59: 15086 search states, depth 136.
private def chunkX59 : List ℕ := [43, 31, 13, 11, 7, 5]
private def chunkY59 : List ℕ := [29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked59 : chunkSearch [(chunkX19, chunkY19, 79), (chunkX20, chunkY20, 991), (chunkX31, chunkY31, 313), (chunkX58, chunkY58, 103)] 256 chunkX59 chunkY59 47 = true := by
  decide +kernel
private theorem chunkKill59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX59 chunkY59 47 → False := by
  apply chunk_sound C [(chunkX19, chunkY19, 79), (chunkX20, chunkY20, 991), (chunkX31, chunkY31, 313), (chunkX58, chunkY58, 103)] ?_ 256 chunkX59 chunkY59 47 chunkChecked59
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill19 C
  · exact chunkKill20 C
  · exact chunkKill31 C
  · exact chunkKill58 C

-- Chunk 60: 15991 search states, depth 91.
private def chunkX60 : List ℕ := [8191, 823, 157, 127, 103, 79, 61, 47, 31, 13, 11, 7, 5]
private def chunkY60 : List ℕ := [11467, 6907, 5023, 2683, 1951, 1033, 751, 487, 313, 43, 29, 19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked60 : chunkSearch [] 256 chunkX60 chunkY60 15493 = true := by
  decide +kernel
private theorem chunkKill60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX60 chunkY60 15493 → False := by
  apply chunk_sound C [] ?_ 256 chunkX60 chunkY60 15493 chunkChecked60
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 61: 28435 search states, depth 120.
private def chunkX61 : List ℕ := [13, 11, 7, 5]
private def chunkY61 : List ℕ := [19, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked61 : chunkSearch [(chunkX59, chunkY59, 47), (chunkX60, chunkY60, 15493)] 256 chunkX61 chunkY61 29 = true := by
  decide +kernel
private theorem chunkKill61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX61 chunkY61 29 → False := by
  apply chunk_sound C [(chunkX59, chunkY59, 47), (chunkX60, chunkY60, 15493)] ?_ 256 chunkX61 chunkY61 29 chunkChecked61
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill59 C
  · exact chunkKill60 C

-- Chunk 62: 15582 search states, depth 120.
private def chunkX62 : List ℕ := [601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5]
private def chunkY62 : List ℕ := [487, 223, 73, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked62 : chunkSearch [] 256 chunkX62 chunkY62 751 = true := by
  decide +kernel
private theorem chunkKill62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX62 chunkY62 751 → False := by
  apply chunk_sound C [] ?_ 256 chunkX62 chunkY62 751 chunkChecked62
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 63: 16695 search states, depth 78.
private def chunkX63 : List ℕ := [131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5]
private def chunkY63 : List ℕ := [74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked63 : chunkSearch [] 256 chunkX63 chunkY63 149503 = true := by
  decide +kernel
private theorem chunkKill63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX63 chunkY63 149503 → False := by
  apply chunk_sound C [] ?_ 256 chunkX63 chunkY63 149503 chunkChecked63
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 64: 17739 search states, depth 93.
private def chunkX64 : List ℕ := [3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5]
private def chunkY64 : List ℕ := [991, 751, 61, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked64 : chunkSearch [] 256 chunkX64 chunkY64 5503 = true := by
  decide +kernel
private theorem chunkKill64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX64 chunkY64 5503 → False := by
  apply chunk_sound C [] ?_ 256 chunkX64 chunkY64 5503 chunkChecked64
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 65: 15566 search states, depth 131.
private def chunkX65 : List ℕ := [223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5]
private def chunkY65 : List ℕ := [751, 61, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked65 : chunkSearch [(chunkX63, chunkY63, 149503), (chunkX64, chunkY64, 5503)] 256 chunkX65 chunkY65 991 = true := by
  decide +kernel
private theorem chunkKill65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX65 chunkY65 991 → False := by
  apply chunk_sound C [(chunkX63, chunkY63, 149503), (chunkX64, chunkY64, 5503)] ?_ 256 chunkX65 chunkY65 991 chunkChecked65
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill63 C
  · exact chunkKill64 C

-- Chunk 66: 18206 search states, depth 61.
private def chunkX66 : List ℕ := [131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5]
private def chunkY66 : List ℕ := [74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked66 : chunkSearch [] 256 chunkX66 chunkY66 149503 = true := by
  decide +kernel
private theorem chunkKill66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX66 chunkY66 149503 → False := by
  apply chunk_sound C [] ?_ 256 chunkX66 chunkY66 149503 chunkChecked66
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 67: 19634 search states, depth 99.
private def chunkX67 : List ℕ := [223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5]
private def chunkY67 : List ℕ := [487, 167, 83, 47, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked67 : chunkSearch [(chunkX66, chunkY66, 149503)] 256 chunkX67 chunkY67 1783 = true := by
  decide +kernel
private theorem chunkKill67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX67 chunkY67 1783 → False := by
  apply chunk_sound C [(chunkX66, chunkY66, 149503)] ?_ 256 chunkX67 chunkY67 1783 chunkChecked67
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill66 C

-- Chunk 68: 21136 search states, depth 119.
private def chunkX68 : List ℕ := [8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5]
private def chunkY68 : List ℕ := [9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked68 : chunkSearch [] 256 chunkX68 chunkY68 15583 = true := by
  decide +kernel
private theorem chunkKill68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX68 chunkY68 15583 → False := by
  apply chunk_sound C [] ?_ 256 chunkX68 chunkY68 15583 chunkChecked68
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 69: 16769 search states, depth 90.
private def chunkX69 : List ℕ := [6121, 5503, 3061, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5]
private def chunkY69 : List ℕ := [1783, 257, 191, 167, 83, 47, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked69 : chunkSearch [] 256 chunkX69 chunkY69 8191 = true := by
  decide +kernel
private theorem chunkKill69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX69 chunkY69 8191 → False := by
  apply chunk_sound C [] ?_ 256 chunkX69 chunkY69 8191 chunkChecked69
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 70: 15826 search states, depth 75.
private def chunkX70 : List ℕ := [15583, 12241, 8191, 6121, 3061, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5]
private def chunkY70 : List ℕ := [18541, 16381, 9343, 6277, 5503, 1783, 257, 191, 167, 83, 47, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked70 : chunkSearch [] 256 chunkX70 chunkY70 24481 = true := by
  decide +kernel
private theorem chunkKill70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX70 chunkY70 24481 → False := by
  apply chunk_sound C [] ?_ 256 chunkX70 chunkY70 24481 chunkChecked70
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 71: 22761 search states, depth 88.
private def chunkX71 : List ℕ := [8191, 6121, 3061, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5]
private def chunkY71 : List ℕ := [6277, 5503, 1783, 257, 191, 167, 83, 47, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked71 : chunkSearch [(chunkX70, chunkY70, 24481)] 256 chunkX71 chunkY71 9343 = true := by
  decide +kernel
private theorem chunkKill71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX71 chunkY71 9343 → False := by
  apply chunk_sound C [(chunkX70, chunkY70, 24481)] ?_ 256 chunkX71 chunkY71 9343 chunkChecked71
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill70 C

-- Chunk 72: 16815 search states, depth 94.
private def chunkX72 : List ℕ := [1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5]
private def chunkY72 : List ℕ := [257, 191, 167, 83, 47, 41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked72 : chunkSearch [(chunkX68, chunkY68, 15583), (chunkX69, chunkY69, 8191), (chunkX71, chunkY71, 9343)] 256 chunkX72 chunkY72 1783 = true := by
  decide +kernel
private theorem chunkKill72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX72 chunkY72 1783 → False := by
  apply chunk_sound C [(chunkX68, chunkY68, 15583), (chunkX69, chunkY69, 8191), (chunkX71, chunkY71, 9343)] ?_ 256 chunkX72 chunkY72 1783 chunkChecked72
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill68 C
  · exact chunkKill69 C
  · exact chunkKill71 C

-- Chunk 73: 23058 search states, depth 113.
private def chunkX73 : List ℕ := [43, 37, 31, 19, 11, 7, 5]
private def chunkY73 : List ℕ := [41, 13, 3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked73 : chunkSearch [(chunkX62, chunkY62, 751), (chunkX65, chunkY65, 991), (chunkX67, chunkY67, 1783), (chunkX72, chunkY72, 1783)] 256 chunkX73 chunkY73 47 = true := by
  decide +kernel
private theorem chunkKill73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX73 chunkY73 47 → False := by
  apply chunk_sound C [(chunkX62, chunkY62, 751), (chunkX65, chunkY65, 991), (chunkX67, chunkY67, 1783), (chunkX72, chunkY72, 1783)] ?_ 256 chunkX73 chunkY73 47 chunkChecked73
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill62 C
  · exact chunkKill65 C
  · exact chunkKill67 C
  · exact chunkKill72 C

-- Chunk 74: 16979 search states, depth 99.
private def chunkX74 : List ℕ := [11, 7, 5]
private def chunkY74 : List ℕ := [3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked74 : chunkSearch [(chunkX17, chunkY17, 43), (chunkX61, chunkY61, 29), (chunkX73, chunkY73, 47)] 256 chunkX74 chunkY74 13 = true := by
  decide +kernel
private theorem chunkKill74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX74 chunkY74 13 → False := by
  apply chunk_sound C [(chunkX17, chunkY17, 43), (chunkX61, chunkY61, 29), (chunkX73, chunkY73, 47)] ?_ 256 chunkX74 chunkY74 13 chunkChecked74
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill17 C
  · exact chunkKill61 C
  · exact chunkKill73 C

-- Chunk 75: 1764 search states, depth 44.
private def chunkX75 : List ℕ := []
private def chunkY75 : List ℕ := [3, 17, 23, 137, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked75 : chunkSearch [(chunkX74, chunkY74, 13)] 256 chunkX75 chunkY75 3 = true := by
  decide +kernel
private theorem chunkKill75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX75 chunkY75 3 → False := by
  apply chunk_sound C [(chunkX74, chunkY74, 13)] ?_ 256 chunkX75 chunkY75 3 chunkChecked75
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill74 C
/-- Complete finite search with no remaining arithmetic branch. -/
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 17, 23, 137, 547] : List ℕ), y ∉ P) : False := by
  apply chunkKill75 C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Sole3SevenFourCertificate

/-!
Unchecked deterministic finite-search certificate for sole repeated prime power 3^7,
branch eight_mod_sixteen, after cancellation of the fixed prime support.
The residual target is 6939/4096; the remaining 3-budget is 3.

The checker adapts @gregplumbly's PR #41247, @aroth01's finite-search checker,
and @adammcarter's merged path/tail bounds. Every composite certificate is an
explicit proper divisor or a gcd checked to be a proper divisor.
GitHub Lean checking remains required; no local Lean was downloaded.
-/

namespace Erdos1052Sole3SevenEightCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A numerical accelerator only: every accepted gcd is checked as a proper divisor. -/
def witnessProduct : ℕ := 397180242974977317946467733312983138228400894624345154392716516744519002131663562953803056052700595701709777928810026748622235707676081881983542083138750388322494615758928458846580565518850443942062733014110602416072319491466021889871515439916783738377346432439393900975165005955409566594723601154853823831369631025418841762223251943238828005852260166244199850766624837003096909550650537245221406712467811371104950124973216399374699576592005062757405506420070361799590802072701615168817530501714513752426975511957421006280462989818742788342666933763549571343923979998034025069858090513914362188975033951846504793080227935823699424584192598485189328343588055273378984964275821641239966807792550047883618931495652906407063013365170586143089167525757712230933173134652374709462265187715806627824817329607833695442673799200687631910326373169942572344512403287113056225769553178448249336855585850584858683362761982546839670725448828712923773667612567979086809667438686488791641791050667575969231569484414230479532894239740232009117740699691773303091119684708756929089128421499549539910224914221771565521619616679621729940017221827357953769111835032059173043253858181666620391018126649164897534202134458239275048243791806376600448534890962473956285033151726890366847751989864416726772310155465518620448494651434755116015180021906171544792868239704937765045733903234649433753961347865748173971576026589708838018737127529321241766227145037659384391909681062752389294407294905939572721693877942638092492440669828494302148401315256432692186560014190193372245797014517298952797669921088386779244783675532397727562612506851517599438167789206057964203917086265857809537740571574217493499882359826834962216540761061962239377182020116940982554149889254690215329632415966537340619669386008238388414611277073996848729329736192374628036393816015052461943859591604598960612271892260483815474861002429132261773277212960776598012693284753949135540861893559620722747868441637475785617956029760475724146130385412584415378543434756978797180440862829742261657887116474276199769103544961211621944557812171288089295309391948299546703731042947645669683359964333845220204681937277795097099067956232096972145151778487298122577982352438940675619571247289721759814160427078795769290173547211790691200222146873878529926485968972905851105232425638269355112771672345920652418868642877289563666015269581785422840735105096404679463136643944276834159135342622710774948524307706280224844023611473330679988612803369468148436701996268732170043986703630692281041147406024600408220834573739167504816889704344714913620970434492197021702362663922068938785386913698580735528129133556149193988870549015369924317762355290226497064830165125919305733091540060145886652323657554415089719157551264900866356473836908696900388429956775588627059308782486811593389827973383742227136490543812961645487364481853574975634603096547945450470641350900821484568347786014521198673193398692654732170110964294339194587718798909120334734007273298789291463638963723499375631758799088350116757838258285269987746061663652986867315137252085816675492918615937035700832344202500330865650275652803292058747102281148032364734315093155397014604280757839809141652829143921460078266060450819804568747871217699694400132361565372789712884756595556694577398127754974905606150593964247308347424946605130313748312265574362089609143569105308792426577211181815180220633742036235740676590641898948783357186395316602308603196513282477677494649727718511142045976817103557109609937217696314755248822490856581149703752514864333074602739117329329547696175812300490125216467614847071971057354458872846704132984251840810891385280110971800649874338467278274266098021234572434503743647893575829480749614935419385186500224726550450576025096857826787792419732201461626786367932739758986224329455106317540714756929033156984626754231539879507339790979206542355652905959393607145277471653676019333516128377476415680930537244201382521957319983042514097610387203380021345012799019142935989652068241104087872790653931725970052625245840041346915136223237972786160620556343495060183804470427535310505358952698457998373970510065689234684780713419124926057039963733688472453579434083395610129712950234024275027120496716006930295155414873843068159594330593464033213209268673846761503917967015699789161966743187429800888403344375122577428678277882015196069456019263415006546127430107847471855918284499709968361528184904754467668020168949982067673506595753649111634442489076063430453582972559054461774401565652078636904977440765045831145193510190997612144854589839008245564154415899718321092964287066551517931749506621170607954178339954209264334864814792190655530017197942606102478190342547400289686845991720252943119837126634733949604247399742115759223700498413077074292694514665134523288943640468769377590022387306366881711390488192572046068299299760859111782117953589882346887188870734736449875346710007272388721117596136179260608733172009502421277802738205688389850806155135413067097211967644480378142146652055260455028069865389419850932899485109920826773389964183685646355617510289841336784274654709093731702478480922371658547753571139113400532435605425118851062268317414590198966518646182158162357478664312290487504968895982620541266058936586190000240775149231663500050159851756243914915537960045908108360790142247957537158495841383582879069866781116415415222343418150136922723356475754038297769433799174651393436693214281884299671062941968864674503900212506679639783210876891951238718205009862795855198933010446926540580146788921736386808717700530398064329182941116923773895801766095832843239490161599958860889208548593768038028916305928597262298893560182969185585099787060902730256757014802409409296169268111593952888463357155570864768732708376280871437048488946396756290446948272475303348311996676702261754385345733328525521278061241242509179346310908141205509059590150413149382389578187919015384393095634310659203741027564870286284073790226982306459290967154250053992400952124752848621359215877702617204320279126383894904815147455460534298109778655480667581325739144336619305903171064735986341954503022959527460837251849319629604845116074329895553416702821081151096028282268044196998560074844561996286809254647958723438146814539762679147063854260122443223776938945876177735324315633201741263302991692620267842330810690429967898793753107443264088716304422107796927489193311550809272525808538488431849524022678767045387734811943207790997956727006868643089735841305767036910398586869850890712441456462290270895548201172304200675759561882980794041171710363822099173111843643026654324938864653126364814495975408471090104617037836035378243065749693512884668404705221900126496827531093976550869107990932168518282308557631971111660211087024262600389627413514272211131870895479875783741668201512359179059043857215332536282704550531698351736348925921437833535214498523894657001346792079458406398898752206963203266427972067618159882049866124326450342777659061648566213497878273721386523654617971681236814100465825796641644818460279165759232040783735641441466822055638192752098856084717472908576065499718582124552722330890231674750078047821570530585892825466454002646341024388512258785160037712268021233974939155118734021682899683127821419076064152708299730959248269289853667168657972971169810459157309157268087794441321790514233610763370273410506455507503569724930269936549081161192812245736009268358683854071361301108803215898774538419614117849562054933264622237785870642560063459235697781348898846419990257118079849098645005644184552339111114955919888612758704544011773704505879166664926899815628593462813133273147305085413692974966952095290148788520304141485257131659405247905773423249539220291068281080775986351452960696642235228409412904035224050119585264381695536292033644864105945929883776027553102470513102368166236289781419398237615229768172435652769633802178223023236652271794594657103810914180163401506856840366882195124551608765977634744340043937945874054772395581841721154343328723626612544656344050804453288096182228345080947073821140978160814298426855074728962436598115108221540371892734175795024315731359429792090541237251834965805915356529556698765336178098669905414387883704414772546684670691820752852194075753676041498079816234473343574179040346333245157474399456672652041619529941651615008780675006428122209460650288155134111221512824811852225048844760676679780088278688581500045091542112984128177422951682271337849749087976760513049751901784145138492397761139895997122232820139725832108019417771775911694880401252084627563881265920523059110074218006736701163991476115907061793781302243132385523927196505072686763583608929577899414575748694852052278159798959259511995389013953439988192827935721359933174471668659449731131712572579091506566026618991754859441759066046046889578918376727970862978567995796301018863676759143785795102253447599271332268812007966267327173236667239847314809001849085436630342758203651523330603141906185331078888630841036548991522777558271317835740955382425901316582961604675203411359218714828123336533878642278893140861392970056502468230007367517004110621346607658898447511585362200705680659200612347659431858696811606581396492129818204854414766986402253448937485562182816414743325011353871182167001840249315463784130315530623950139854654466814136460077054108250594253919673791235209621201491165447068819051355817289921511468353429318919960226483836584003145122384777046003986792674078221686446611452466630411704654537966099022374629510649387413135617621594372774973758932242270071703510423050547806263583395898694062996706690170279719715853301342718493606479890386482744772586394175324076848857887778462035644597464475037739609501155561751050144708278672844586379843392765590564452876308276919194886188948097291172857613696238547330822234181354969426706768566224947282506982632541943703561066307954071760543948018588722554522716171786011890481435514473184262636552106879646874111170439340323073963905080605462936877941769710520347068007084733938843395843875319346496943771410646440848308105642958991753269912777101824961647249497260608980165929454149776664430662733251295189580529825208820811601397131810626999377314511869063012789348750314179325951813713100699023947548455474655600679540155657647339685297681440366161838838146234857723106518145084183480868496149190908983067834900917929375960690783322834520640987692495593555419612623993117874315581476827074579216652723338134171792808888666460027287099266524638797717358999625615856122575193726047962274528438432087860383583962451542397027417035194311596209432421448857189585168559690667070589858526584861942537345958100436617056630785768945269951159563116710287520469071836833367778860364096765506981442548620695119529728835474935618013554449882949801934807030497167153304200058627661479438623508449577321577424976005016719229850150213620383339898668113571748969684276506645047008666415574631069209691327020387675721627691876740575919800646880444648693728875807378420307205416743241600437908412758693171723634938164955165509439815022283615353311356354427817668258813785553369014122759675031675031174458116745220612392561779195559432073424224169235041790185750796079732744280325333961408069269747107260023004670824454698874381301401147860952159956741375877485115050953412361360785644717507633814805073224122668687154173220593350872797181707100368893278289984111606338913231555007061290535212521722001280291989925619990403796154586078485116334419724905020860154960119378859806963293957062977732163574767312023748728898906454051522975071767786406485000558642082221346978533431909179284453224602373627505199955452432923689891110297607953179085418809287819203515014379630984922074881966361846009444512285523310318587392218871837278141452791654251356936942672582523498811411927812706358339099802854616400398524015363765235392500865647686724814716703076238808790851360844572331873901813339981629881608275735562194900030176541765017301097148461338636813587772028647666579802893069272602055234413333738099634234320587195693827294997848416973016801862036328540551622224455933547271159577151768539594425935937996543137568673143879490058701895716129277831374147739981811852248679114186322044422731309903730979151530141670134224158599074138851342014893003996878668848581904976493824982475297912660326800442217056438135268820161359427408607793167588216687070890356035553680508484185178645597925068444896335432617593548311532975192536541777771158785261933966043112738766465646490994855487406223752667457623345485

/-- Cheap factors handle common composites; gcd avoids scanning all factors on primes. -/
def fallbackValues : List ℕ := [1681, 3149, 3869, 4307, 7181, 12877, 3127, 3569, 7811, 5371, 5671, 6313, 8509, 9167, 9259, 9263, 11461, 12997, 14101, 16109, 22577, 51353, 74621, 5969, 8321, 8927, 11183, 12533, 13199, 13207, 13261, 13667, 15347, 15403, 17447, 18419, 18643, 18827, 19549, 22201, 22387, 23489, 25019, 26969, 29111, 38503, 41527, 43699, 47261, 52271, 52357, 55357, 57401, 65771, 75917, 89351, 96683, 97217, 105641, 113059, 128329, 131273, 133759, 137107, 159329, 184193, 193429, 193693, 229597, 233383, 279943, 284891, 310991, 330601, 532877, 685021, 719077, 831157, 1065517, 1086571, 1487329, 1544371, 1665803, 2372141, 2385359, 2704147, 4370347, 4677271, 11439557, 472667087]

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
     else if v ∈ F ∧ v ∉ fallbackValues then false
     else F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0))

private theorem any_factor_sound {F : List ℕ} {v : ℕ}
    (h : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := h
  exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · exact any_factor_sound hsmall
  · dsimp only at hlarge
    by_cases h1 : Nat.gcd v witnessProduct = 1
    · simp only [if_pos h1, Bool.false_eq_true] at hlarge
    by_cases hg : 1 < Nat.gcd v witnessProduct ∧ Nat.gcd v witnessProduct < v
    · exact ⟨Nat.gcd v witnessProduct, hg.1, hg.2, Nat.gcd_dvd_left v witnessProduct⟩
    by_cases hh : v ∈ F ∧ v ∉ fallbackValues
    · simp only [if_neg h1, if_neg hg, if_pos hh, Bool.false_eq_true] at hlarge
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg, if_neg hh] using hlarge
    exact any_factor_sound hF

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 6939 * X.prod ≤ 8192 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 4 == 0 then 2 else 3

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 8192 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 6939 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 8192 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 6939 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 4 ∣ 3 ^ a * s) : 3 ^ 4 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 4 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 6939 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 8192 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 6939 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 6939 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (8192 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (8192 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 8192 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6939) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 8192 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 6939 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 8192 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 6939 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (8192 / 6939) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (8192 / 6939) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 8192 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 6939 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 4 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6939) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (8192 / 6939) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6939) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (8192 / 6939) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (8192 / 6939) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (8192 / 6939) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/-- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 41, 53, 47, 59, 79, 67, 61, 71, 73, 83, 97, 113, 107, 101, 89, 131, 163, 173, 151, 167, 103, 109, 157, 127, 137, 149, 139, 211, 223, 181, 283, 313, 199, 271, 239, 191, 193, 197, 317, 179, 233, 227, 251, 281, 293, 269, 241, 229, 257, 307, 337, 367, 397, 379, 419, 277, 347, 389, 449, 491, 263, 311, 353, 373, 479, 563, 431, 359, 421, 467, 541, 349, 401, 509, 571, 709, 439, 461, 557, 409, 457, 463, 821, 523, 677, 577, 653, 331, 503, 593, 613, 661, 809, 383, 443, 743, 599, 499, 547, 619, 673, 719, 757, 853, 569, 433, 659, 691, 887, 631, 641, 733, 761, 859, 1013, 1019, 701, 787, 829, 919, 1033, 1129, 521, 601, 617, 643, 647, 683, 797, 839, 983, 1009, 1051, 1277, 1307, 487, 739, 827, 857, 863, 883, 937, 1039, 1103, 1123, 1187, 2113, 607, 769, 773, 907, 997, 1031, 1109, 1151, 1153, 1237, 1361, 1571, 1607, 1621, 1681, 1721, 1777, 1877, 2351, 2617, 587, 751, 811, 823, 911, 991, 1061, 1181, 1201, 1223, 1283, 1367, 1453, 1597, 1847, 2543, 3149, 727, 1021, 1087, 1097, 1381, 1429, 1447, 1487, 1511, 1609, 1613, 1697, 1801, 1861, 1873, 1879, 1901, 2153, 2837, 3067, 3869, 881, 929, 941, 971, 977, 1117, 1171, 1229, 1249, 1279, 1297, 1321, 1427, 1451, 1483, 1493, 1601, 2339, 2371, 2551, 3457, 3499, 3539, 5119, 947, 953, 967, 1193, 1217, 1259, 1291, 1303, 1433, 1439, 1459, 1559, 1619, 1627, 1663, 1741, 1759, 1997, 2027, 2081, 2239, 2347, 2357, 2423, 2437, 2557, 2711, 2797, 2887, 3089, 3187, 3433, 4271, 4861, 1049, 1091, 1093, 1213, 1231, 1373, 1531, 1543, 1553, 1579, 1637, 1783, 1871, 1949, 1987, 2017, 2089, 2129, 2137, 2143, 2243, 2309, 2311, 2411, 2591, 2677, 2683, 2719, 2767, 2801, 2879, 2969, 3041, 3137, 3163, 3209, 3229, 3511, 3527, 3623, 3673, 3691, 3767, 3797, 3931, 4073, 4297, 877, 1063, 1163, 1289, 1301, 1423, 1499, 1567, 1657, 1667, 1693, 1699, 1723, 1789, 1811, 1823, 1831, 1933, 1951, 1979, 1993, 2003, 2029, 2039, 2099, 2131, 2203, 2251, 2273, 2381, 2383, 2447, 2459, 2477, 2609, 2633, 2791, 2999, 3169, 3259, 3389, 3391, 3571, 3637, 3779, 4201, 4307, 4703, 4789, 4817, 5669, 5741, 5813, 7181, 12877, 1069, 1319, 1327, 1583, 1709, 1747, 1973, 1999, 2011, 2087, 2179, 2207, 2237, 2297, 2333, 2467, 2531, 2549, 2579, 2593, 2659, 2687, 2689, 2693, 2731, 2833, 2851, 2861, 2953, 2957, 3023, 3061, 3109, 3127, 3271, 3301, 3371, 3449, 3463, 3469, 3569, 3583, 3709, 3793, 3863, 3911, 3947, 4003, 4099, 4157, 4211, 4229, 4243, 4253, 4289, 4357, 4603, 4643, 4903, 5023, 5039, 5059, 5081, 5153, 5179, 5279, 5323, 5639, 5749, 5879, 5939, 6091, 6151, 6197, 6481, 6637, 6689, 6793, 7213, 7741, 7811, 9103, 10369, 11311, 1471, 1523, 1549, 1867, 1889, 1913, 2053, 2069, 2111, 2161, 2221, 2269, 2281, 2293, 2341, 2393, 2473, 2539, 2621, 2663, 2671, 2707, 2749, 2753, 2777, 2789, 2803, 2971, 3011, 3037, 3083, 3181, 3221, 3257, 3323, 3359, 3461, 3529, 3557, 3581, 3593, 3617, 3671, 3697, 3821, 3823, 3929, 3967, 4133, 4219, 4451, 4507, 4523, 4547, 4561, 4591, 4691, 4721, 4723, 4787, 4813, 4987, 4993, 4999, 5171, 5197, 5309, 5371, 5501, 5521, 5653, 5701, 5779, 5783, 5821, 5851, 5857, 5861, 6067, 6079, 6113, 6131, 6133, 6203, 6329, 6529, 6761, 6863, 6983, 7001, 7019, 7237, 7901, 8273, 8563, 8677, 8803, 8849, 9007, 9013, 9161, 9349, 9377, 9439, 9949, 11587, 11909, 12437, 12799, 12841, 13183, 13441, 14639, 15217, 17093, 17551, 18671, 20789, 23789, 26111, 29959, 46141, 1399, 1409, 1481, 1733, 1753, 1907, 1931, 2063, 2267, 2389, 2441, 2503, 2521, 2647, 2699, 2713, 2819, 2843, 2897, 2903, 2917, 2939, 2963, 3019, 3049, 3079, 3121, 3191, 3203, 3217, 3251, 3253, 3299, 3313, 3319, 3347, 3407, 3491, 3517, 3533, 3541, 3559, 3631, 3643, 3719, 3761, 3769, 3833, 3847, 3877, 3881, 3907, 3917, 3923, 4007, 4013, 4021, 4049, 4093, 4127, 4129, 4153, 4177, 4217, 4241, 4261, 4283, 4349, 4373, 4457, 4481, 4519, 4549, 4583, 4597, 4621, 4639, 4657, 4679, 4729, 4733, 4751, 4801, 4831, 4909, 4919, 4967, 4969, 5009, 5021, 5167, 5189, 5209, 5233, 5237, 5261, 5333, 5351, 5413, 5419, 5431, 5477, 5483, 5503, 5519, 5527, 5557, 5563, 5641, 5651, 5659, 5671, 5717, 5743, 5791, 5801, 5827, 5849, 5867, 5881, 5897, 5927, 6073, 6143, 6163, 6199, 6247, 6271, 6313, 6343, 6361, 6427, 6449, 6473, 6521, 6547, 6551, 6569, 6571, 6577, 6581, 6599, 6737, 6781, 6803, 6959, 6961, 7043, 7057, 7069, 7151, 7283, 7351, 7393, 7411, 7417, 7433, 7477, 7487, 7547, 7577, 7607, 7699, 7727, 7817, 7829, 7853, 7877, 7919, 7937, 7949, 8011, 8017, 8039, 8053, 8089, 8123, 8219, 8221, 8317, 8377, 8509, 8513, 8573, 8599, 8627, 8669, 8689, 8707, 8713, 8737, 8753, 8779, 8783, 8831, 8893, 8933, 8941, 8971, 9067, 9091, 9109, 9167, 9199, 9209, 9227, 9259, 9263, 9319, 9403, 9413, 9613, 9643, 9661, 9721, 9851, 9883, 9887, 9931, 9967, 10061, 10069, 10211, 10313, 10429, 10459, 10589, 10651, 10667, 10837, 10861, 10867, 10889, 10891, 10939, 11083, 11161, 11243, 11321, 11461, 11731, 11827, 11933, 11971, 12143, 12239, 12457, 12479, 12539, 12997, 13103, 13159, 13267, 13417, 13463, 13469, 13553, 13567, 13627, 13649, 13693, 13729, 13967, 14071, 14101, 14387, 14447, 14479, 14561, 14669, 14821, 15017, 15263, 15299, 15439, 15667, 16061, 16109, 16433, 16451, 16763, 16927, 17167, 17209, 17351, 17417, 17657, 17957, 18013, 18049, 18133, 18637, 18757, 18911, 18973, 19309, 19319, 20051, 20123, 20333, 20369, 20611, 21803, 22441, 22577, 22619, 22699, 23039, 23197, 23917, 24151, 24379, 24407, 25037, 25703, 27791, 27917, 28559, 29347, 29741, 29851, 29947, 30097, 30307, 32363, 32839, 33629, 34061, 34721, 34919, 35081, 36943, 38039, 38287, 38371, 40961, 42331, 42839, 46769, 47387, 47819, 48859, 49921, 50321, 51353, 51827, 52561, 53881, 54167, 55243, 55813, 58153, 61417, 66413, 73951, 74621, 74887, 114329, 145601, 156631, 292577, 1787, 2083, 2141, 2213, 2287, 2377, 2399, 2729, 2741, 2909, 2927, 3001, 3307, 3329, 3331, 3343, 3361, 3373, 3413, 3467, 3547, 3613, 3677, 3701, 3727, 3733, 3739, 3803, 3853, 3889, 3919, 3943, 3989, 4027, 4051, 4079, 4111, 4139, 4159, 4273, 4327, 4339, 4363, 4391, 4409, 4421, 4423, 4441, 4483, 4513, 4517, 4637, 4651, 4793, 4799, 4871, 4889, 4931, 4937, 4943, 4951, 4973, 5003, 5011, 5051, 5077, 5087, 5101, 5107, 5227, 5281, 5303, 5347, 5387, 5393, 5399, 5407, 5441, 5471, 5507, 5531, 5569, 5573, 5623, 5657, 5683, 5689, 5807, 5839, 5843, 5903, 5923, 5969, 5987, 6007, 6011, 6037, 6043, 6211, 6217, 6221, 6263, 6299, 6317, 6373, 6553, 6563, 6607, 6619, 6659, 6661, 6709, 6733, 6779, 6827, 6829, 6857, 6911, 6917, 6949, 6967, 6971, 6997, 7013, 7039, 7079, 7121, 7129, 7193, 7211, 7219, 7243, 7247, 7253, 7331, 7349, 7523, 7529, 7537, 7549, 7559, 7561, 7583, 7589, 7603, 7621, 7639, 7643, 7669, 7673, 7681, 7703, 7753, 7757, 7793, 7823, 7873, 7879, 7907, 7951, 7963, 8069, 8101, 8111, 8117, 8147, 8167, 8171, 8179, 8209, 8233, 8237, 8291, 8293, 8297, 8321, 8329, 8353, 8363, 8369, 8389, 8419, 8429, 8431, 8443, 8461, 8501, 8521, 8527, 8537, 8539, 8609, 8641, 8647, 8693, 8731, 8741, 8747, 8761, 8807, 8819, 8927, 8929, 8951, 8999, 9001, 9011, 9041, 9043, 9059, 9137, 9203, 9239, 9241, 9277, 9283, 9311, 9371, 9419, 9431, 9433, 9437, 9463, 9479, 9497, 9547, 9587, 9623, 9631, 9679, 9697, 9749, 9791, 9811, 9817, 9829, 9901, 10009, 10111, 10139, 10151, 10169, 10193, 10223, 10267, 10289, 10301, 10303, 10321, 10457, 10463, 10477, 10499, 10513, 10627, 10639, 10687, 10691, 10723, 10847, 10853, 10859, 10883, 10903, 10937, 10949, 10957, 11003, 11047, 11057, 11059, 11071, 11113, 11119, 11173, 11183, 11213, 11287, 11317, 11329, 11353, 11369, 11437, 11471, 11489, 11497, 11519, 11549, 11579, 11593, 11657, 11689, 11699, 11743, 11777, 11813, 11831, 11887, 11897, 11903, 11927, 11969, 11987, 12011, 12037, 12049, 12107, 12109, 12161, 12197, 12211, 12227, 12241, 12253, 12269, 12289, 12323, 12347, 12391, 12487, 12511, 12533, 12547, 12577, 12611, 12637, 12641, 12659, 12703, 12721, 12757, 12791, 12823, 12829, 12889, 12899, 12907, 12919, 12923, 12953, 12959, 12973, 12979, 13003, 13009, 13043, 13063, 13099, 13127, 13187, 13199, 13207, 13229, 13261, 13291, 13313, 13337, 13367, 13451, 13477, 13487, 13499, 13513, 13523, 13667, 13687, 13691, 13697, 13751, 13759, 13789, 13799, 13807, 13877, 13913, 13933, 13997, 14173, 14177, 14221, 14293, 14303, 14369, 14401, 14437, 14449, 14503, 14519, 14533, 14557, 14633, 14699, 14723, 14753, 14759, 14767, 14771, 14783, 14813, 14843, 14851, 14879, 14887, 14891, 14923, 14939, 14969, 14983, 15083, 15131, 15137, 15149, 15161, 15187, 15259, 15271, 15287, 15289, 15319, 15331, 15347, 15377, 15403, 15461, 15473, 15511, 15541, 15551, 15581, 15583, 15601, 15619, 15641, 15643, 15649, 15661, 15683, 15731, 15797, 15823, 15859, 15887, 15919, 15923, 15973, 15991, 16067, 16069, 16073, 16097, 16139, 16141, 16183, 16189, 16223, 16229, 16267, 16369, 16481, 16561, 16603, 16619, 16661, 16693, 16747, 16883, 16901, 16903, 16987, 17011, 17021, 17033, 17041, 17047, 17123, 17183, 17191, 17257, 17291, 17321, 17341, 17359, 17377, 17387, 17447, 17449, 17477, 17569, 17579, 17581, 17623, 17659, 17669, 17713, 17791, 17891, 17923, 17959, 17989, 18041, 18047, 18077, 18181, 18217, 18233, 18287, 18289, 18353, 18379, 18419, 18461, 18517, 18583, 18587, 18643, 18691, 18719, 18827, 18913, 18917, 18947, 19001, 19141, 19157, 19213, 19219, 19249, 19259, 19267, 19301, 19373, 19427, 19471, 19477, 19549, 19571, 19583, 19597, 19699, 19759, 19801, 19853, 19913, 19963, 19979, 20063, 20101, 20107, 20201, 20219, 20231, 20341, 20359, 20399, 20411, 20441, 20509, 20563, 20641, 20681, 20753, 20759, 20809, 20849, 20873, 20879, 20887, 20897, 20921, 20947, 21017, 21019, 21061, 21101, 21139, 21179, 21227, 21269, 21313, 21323, 21379, 21383, 21401, 21407, 21481, 21503, 21521, 21587, 21589, 21617, 21817, 21821, 21841, 21871, 21991, 22013, 22037, 22063, 22067, 22091, 22147, 22159, 22201, 22247, 22283, 22303, 22369, 22381, 22387, 22447, 22453, 22469, 22613, 22643, 22717, 22721, 22739, 22783, 22787, 22807, 22861, 22907, 22963, 22973, 23071, 23099, 23117, 23143, 23167, 23201, 23269, 23291, 23357, 23431, 23447, 23489, 23497, 23509, 23609, 23669, 23743, 23909, 23911, 23957, 24007, 24023, 24077, 24097, 24109, 24137, 24169, 24179, 24247, 24251, 24337, 24419, 24517, 24533, 24551, 24877, 24917, 24923, 25013, 25019, 25033, 25057, 25097, 25111, 25147, 25153, 25219, 25247, 25307, 25409, 25463, 25469, 25561, 25667, 25733, 25793, 25801, 25919, 25981, 26083, 26119, 26141, 26153, 26189, 26203, 26261, 26459, 26489, 26597, 26627, 26723, 26731, 26881, 26953, 26969, 26993, 27191, 27241, 27361, 27397, 27407, 27509, 27581, 27583, 27611, 27617, 27647, 27737, 27743, 27793, 27799, 27823, 27827, 28027, 28069, 28163, 28229, 28349, 28387, 28409, 28439, 28477, 28591, 28627, 28643, 28649, 28711, 28729, 28771, 28807, 28933, 28979, 29021, 29023, 29111, 29129, 29303, 29311, 29473, 29629, 29663, 29669, 29753, 29761, 29873, 29879, 29983, 30071, 30113, 30313, 30427, 30431, 30497, 30637, 30671, 30871, 30911, 30949, 31013, 31039, 31139, 31231, 31321, 31391, 31469, 31531, 31643, 31657, 31793, 31883, 32069, 32233, 32261, 32423, 32479, 32491, 32569, 32621, 32801, 32803, 32939, 32971, 33203, 33311, 33329, 33343, 33359, 33409, 33469, 33479, 33529, 33601, 33617, 33769, 33773, 33857, 33863, 33937, 34019, 34039, 34123, 34283, 34589, 34687, 34883, 35111, 35363, 35393, 35531, 35617, 35753, 35771, 35803, 35809, 35911, 35923, 36013, 36037, 36097, 36217, 36251, 36269, 36307, 36343, 36383, 36389, 36469, 36683, 36713, 36847, 36871, 36877, 36919, 36979, 37061, 37223, 37273, 37313, 37397, 37447, 37507, 37517, 37537, 37579, 37657, 37783, 37799, 37951, 37967, 38167, 38183, 38197, 38281, 38317, 38501, 38503, 38713, 38977, 39089, 39103, 39119, 39181, 39191, 39241, 39293, 39313, 39359, 39443, 39679, 39779, 39847, 39863, 39971, 39983, 40063, 40093, 40193, 40253, 40543, 40699, 40709, 40787, 40883, 40933, 40949, 41023, 41113, 41161, 41201, 41281, 41299, 41351, 41411, 41491, 41527, 41539, 41549, 41641, 41651, 41801, 41863, 41947, 42017, 42227, 42293, 42323, 42403, 42487, 42533, 42589, 42643, 42689, 43013, 43159, 43189, 43649, 43661, 43699, 43711, 43991, 44279, 44357, 44383, 44497, 44621, 44633, 44699, 44711, 44819, 44867, 44887, 44971, 45119, 45181, 45191, 45263, 45341, 45491, 45553, 45569, 45757, 45823, 45833, 45853, 46049, 46103, 46181, 46219, 46229, 46271, 46279, 46307, 46457, 46549, 46601, 46649, 46663, 46747, 46757, 47237, 47261, 47293, 47309, 47507, 47591, 47657, 47807, 47881, 47981, 48121, 48751, 48781, 48907, 49171, 49207, 49531, 49603, 49613, 49697, 49823, 50047, 50147, 50221, 50387, 50423, 50459, 50647, 50683, 50741, 50839, 51001, 51151, 51283, 51349, 51539, 51767, 51769, 51803, 51853, 51913, 51991, 52057, 52069, 52153, 52201, 52271, 52357, 52489, 52511, 52721, 52747, 53129, 53161, 53171, 53197, 53309, 53507, 53549, 53693, 53777, 53857, 54013, 54181, 54401, 54493, 54767, 54851, 55163, 55357, 55381, 55541, 55631, 55661, 55717, 55793, 55823, 55889, 56081, 56453, 56489, 56531, 56671, 56687, 56821, 56957, 57119, 57179, 57271, 57349, 57401, 57457, 57527, 57557, 57809, 57847, 57947, 58067, 58321, 58417, 58537, 58699, 58733, 58897, 58907, 58991, 59011, 59021, 59093, 59119, 59159, 59167, 59219, 59359, 59497, 60271, 60521, 61357, 61967, 62137, 62141, 62143, 62171, 62563, 62591, 62603, 62903, 62983, 63067, 63199, 63347, 63367, 63409, 63439, 63499, 63521, 63533, 63599, 63667, 63709, 63901, 64579, 64763, 64811, 64853, 65099, 65141, 65381, 65539, 65579, 65581, 65699, 65771, 65827, 65899, 66403, 66491, 66499, 66701, 66733, 67213, 67273, 67429, 67559, 67567, 67763, 67883, 67931, 68281, 68311, 68389, 68683, 68699, 69257, 69383, 69431, 69439, 69779, 69941, 70223, 70249, 70717, 70891, 70901, 70921, 71129, 71341, 71413, 71549, 72229, 72493, 73061, 73351, 73523, 73877, 73939, 74161, 74311, 74317, 74381, 74611, 74713, 74857, 74873, 75011, 75013, 75169, 75209, 75289, 75407, 75611, 75709, 75721, 75917, 76091, 76717, 76831, 77153, 77237, 77509, 77617, 77863, 79087, 79559, 79801, 80447, 80909, 81041, 81049, 81703, 81817, 81869, 82141, 82207, 82471, 82507, 82657, 82723, 83063, 83269, 83561, 83773, 83857, 83903, 83911, 84457, 84533, 84551, 84731, 84913, 85237, 85363, 85621, 85819, 86389, 86509, 86561, 86711, 87359, 87433, 87961, 88289, 88327, 88513, 88591, 88657, 88721, 88747, 88843, 89113, 89351, 89519, 89527, 89983, 90271, 90599, 90977, 91081, 91237, 91381, 91493, 91823, 92077, 92791, 92899, 92957, 93077, 93337, 93581, 93893, 93997, 94109, 94219, 94253, 94343, 94439, 94513, 94781, 95189, 95231, 95723, 95929, 96233, 96457, 96557, 96683, 96821, 96907, 97159, 97213, 97217, 97931, 97973, 98377, 98893, 99013, 99233, 99251, 99559, 99607, 100151, 100279, 100669, 100823, 101749, 101863, 102061, 102679, 103177, 103553, 103787, 103843, 104047, 104161, 104347, 104849, 105019, 105277, 105319, 105641, 105667, 105761, 105863, 106121, 106963, 107137, 107227, 107449, 107641, 107827, 108917, 109537, 110269, 110321, 110501, 110573, 111119, 111149, 111211, 111439, 111833, 111871, 112331, 112997, 113059, 113167, 113171, 113683, 114217, 114769, 115831, 116041, 116741, 116803, 117251, 117773, 117883, 118147, 118411, 118691, 119503, 119533, 119653, 119813, 120349, 121259, 121349, 121421, 122693, 122839, 122971, 123499, 123803, 124471, 124529, 125803, 126757, 127597, 127649, 127669, 127703, 128329, 128437, 128903, 129097, 129229, 129263, 129361, 129527, 130483, 130811, 131023, 131273, 132739, 133073, 133103, 133649, 133717, 133759, 134503, 135647, 135893, 136739, 137107, 137143, 137573, 138079, 138587, 139273, 139537, 141551, 141697, 142433, 142501, 142949, 144611, 144899, 145007, 145063, 145121, 145177, 145589, 145637, 146009, 146203, 146833, 147773, 148549, 149257, 149531, 149867, 150061, 150889, 150979, 152441, 152953, 152981, 153269, 154267, 154619, 154897, 155741, 155783, 156041, 156329, 156361, 157483, 157733, 157877, 158993, 159329, 160009, 160751, 162143, 162263, 163633, 164231, 164531, 165211, 166259, 166457, 168043, 168071, 168263, 168409, 168769, 168781, 168937, 168943, 169069, 170503, 171271, 171427, 172001, 172243, 172973, 173219, 174443, 175129, 175211, 175811, 176819, 177761, 179951, 180751, 181399, 182561, 182603, 182803, 183349, 183497, 184193, 184351, 184553, 184879, 184993, 185089, 185123, 185723, 185737, 186481, 188311, 188677, 189467, 189593, 189961, 190031, 190793, 191027, 191089, 191497, 192121, 193013, 193357, 193373, 193429, 193693, 193741, 193789, 193841, 196073, 198083, 198571, 198659, 198689, 199931, 201673, 202613, 202757, 203309, 203821, 206383, 207463, 207497, 207721, 208991, 209299, 209357, 209449, 210127, 210437, 212837, 212909, 213449, 213589, 213721, 213881, 215393, 215447, 215899, 217859, 218711, 219647, 221453, 221623, 223051, 224729, 225263, 225601, 227431, 227569, 227611, 229153, 229597, 229939, 231607, 233341, 233383, 235577, 236507, 237151, 237161, 238723, 238837, 240997, 241781, 241861, 242161, 242887, 242989, 244859, 244877, 245899, 246073, 246121, 247601, 249419, 251201, 251969, 257707, 258499, 259627, 260569, 261631, 262819, 264553, 265819, 267581, 267913, 268199, 270121, 270421, 270553, 270593, 270833, 271549, 273001, 274147, 274403, 277073, 277919, 279397, 279551, 279943, 283117, 284413, 284891, 285457, 289897, 290141, 292661, 294103, 295871, 297023, 297601, 298247, 301403, 303307, 303469, 304489, 304933, 304961, 306301, 306479, 307589, 308291, 308813, 310991, 316321, 316499, 319279, 321449, 321721, 324329, 326023, 326581, 330427, 330601, 330887, 331613, 336653, 338777, 338993, 339223, 342347, 342553, 347731, 348731, 349381, 350869, 354911, 355609, 357509, 357667, 357733, 357989, 361223, 370511, 371071, 374531, 383521, 386731, 386809, 390479, 390821, 394039, 395851, 397099, 400199, 400429, 401161, 405869, 406267, 407179, 407377, 408803, 411031, 411683, 414629, 421621, 422339, 426691, 432479, 432713, 433229, 436481, 443867, 444289, 448999, 450707, 455047, 455263, 455761, 456679, 459007, 460987, 462131, 462851, 462863, 472541, 474049, 479951, 480071, 483883, 484153, 485371, 486443, 499507, 507809, 514561, 515839, 515843, 524047, 532877, 533459, 533711, 534637, 536147, 536999, 542071, 559201, 561083, 565109, 569263, 569729, 570413, 572879, 572963, 573163, 577007, 585853, 586273, 587677, 590771, 600463, 604559, 605503, 606041, 620663, 620909, 622529, 626833, 632447, 660277, 682277, 685021, 685519, 694091, 704303, 716161, 719077, 723353, 725723, 736639, 751943, 752299, 757487, 763957, 765199, 768983, 769411, 771227, 773713, 784471, 793901, 804409, 811691, 815197, 816691, 829949, 831157, 839999, 844601, 897571, 899321, 903691, 903949, 908893, 909071, 923453, 925997, 927779, 935791, 938279, 938387, 958289, 963691, 989981, 1003729, 1007519, 1012171, 1065517, 1068103, 1076443, 1086571, 1089383, 1090711, 1094633, 1128557, 1129663, 1169081, 1175857, 1185697, 1188667, 1207903, 1217977, 1235327, 1238921, 1244053, 1279661, 1292113, 1342063, 1347341, 1358491, 1383737, 1389587, 1392851, 1393027, 1394633, 1402309, 1423237, 1430089, 1435339, 1457891, 1482541, 1487329, 1501961, 1544371, 1650137, 1665803, 1672963, 1713797, 1742249, 1762793, 1806341, 1822427, 1907377, 1960901, 1967107, 2028203, 2036831, 2178263, 2198003, 2207017, 2208053, 2246581, 2247127, 2268691, 2298853, 2311333, 2372141, 2385359, 2387729, 2445721, 2460301, 2485513, 2591471, 2617067, 2678167, 2704147, 2715617, 2895073, 3000967, 3095107, 3160291, 3251933, 3297383, 3326593, 3448043, 3621721, 3728891, 3885499, 3891157, 4110269, 4236803, 4259263, 4259543, 4316483, 4324081, 4370347, 4432591, 4507469, 4569391, 4633021, 4677271, 4842251, 4882061, 4898981, 5070673, 5125639, 5149013, 5280647, 5416303, 5427251, 5452933, 5681177, 5800591, 5863733, 6477533, 6780743, 6886171, 7859191, 7980811, 8338021, 8351173, 8479057, 8652781, 9784097, 10575563, 10876919, 11439557, 12022303, 12612881, 13226729, 13343303, 14965453, 15040651, 17668877, 17682347, 23933983, 24700649, 30113429, 32475979, 46435871, 46810721, 87386921, 472667087]

/-- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-! Bounded proof chunks with explicit previously proved state boundaries.
The holes pattern follows @aroth01 #42246 and the credited submission #43638. -/
/-- Bounded exhaustive search; every accepting leaf is an exact contradiction. -/
def chunkSearch (holes : List (List ℕ × List ℕ × ℕ)) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if (X, Y, N) ∈ holes then true
      else if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && chunkSearch holes fuel X Y N'
        else decide (N ∉ X) && chunkSearch holes fuel (N :: X) Y N && chunkSearch holes fuel X (N :: Y) N

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      chunkSearch holes fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [chunkSearch] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hstep : winOk X Y factors N (advance X Y N) = true ∧
            chunkSearch holes fuel X Y (advance X Y N) = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact chunk_sound C holes hh fuel X Y (advance X Y N) hstep.2 (extend C hs hstep.1)
      · have hstep : (N ∉ X ∧ chunkSearch holes fuel (N :: X) Y N = true) ∧
            chunkSearch holes fuel X (N :: Y) N = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N hstep.1.2 (incl hs hy hstep.1.1)
        · exact chunk_sound C holes hh fuel X (N :: Y) N hstep.2 (excl hs hy)


-- Chunk 0: 20493 search states, depth 101.
private def chunkX0 : List ℕ := [103, 79, 61, 31, 17, 13, 7, 5]
private def chunkY0 : List ℕ := [67, 19, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked0 : chunkSearch [] 352 chunkX0 chunkY0 127 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 127 → False := by
  apply chunk_sound C [] ?_ 352 chunkX0 chunkY0 127 chunkChecked0
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 1: 15777 search states, depth 95.
private def chunkX1 : List ℕ := [31, 17, 13, 7, 5]
private def chunkY1 : List ℕ := [61, 19, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked1 : chunkSearch [] 352 chunkX1 chunkY1 67 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 67 → False := by
  apply chunk_sound C [] ?_ 352 chunkX1 chunkY1 67 chunkChecked1
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 2: 16933 search states, depth 85.
private def chunkX2 : List ℕ := [15391, 12241, 8191, 6121, 3061, 1531, 991, 751, 383, 47, 37, 31, 19, 13, 7, 5]
private def chunkY2 : List ℕ := [16381, 7927, 6007, 3847, 1663, 311, 281, 191, 127, 103, 73, 61, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked2 : chunkSearch [] 352 chunkX2 chunkY2 24481 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 24481 → False := by
  apply chunk_sound C [] ?_ 352 chunkX2 chunkY2 24481 chunkChecked2
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 3: 17581 search states, depth 107.
private def chunkX3 : List ℕ := [751, 383, 47, 37, 31, 19, 13, 7, 5]
private def chunkY3 : List ℕ := [311, 281, 191, 127, 103, 73, 61, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked3 : chunkSearch [(chunkX2, chunkY2, 24481)] 352 chunkX3 chunkY3 991 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 991 → False := by
  apply chunk_sound C [(chunkX2, chunkY2, 24481)] ?_ 352 chunkX3 chunkY3 991 chunkChecked3
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill2 C

-- Chunk 4: 17287 search states, depth 110.
private def chunkX4 : List ℕ := [786271, 524287, 131071, 24571, 8191, 6143, 823, 103, 61, 37, 31, 19, 13, 7, 5]
private def chunkY4 : List ℕ := [786431, 730823, 499711, 374783, 365411, 316031, 262111, 196583, 72223, 60901, 54167, 39503, 31231, 19751, 16381, 14207, 7103, 4937, 4513, 4391, 2927, 2663, 1951, 1151, 1097, 887, 617, 487, 443, 383, 191, 127, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked4 : chunkSearch [] 352 chunkX4 chunkY4 974431 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 974431 → False := by
  apply chunk_sound C [] ?_ 352 chunkX4 chunkY4 974431 chunkChecked4
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 5: 15359 search states, depth 76.
private def chunkX5 : List ℕ := [524287, 131071, 24571, 8191, 6143, 823, 103, 61, 37, 31, 19, 13, 7, 5]
private def chunkY5 : List ℕ := [786271, 730823, 499711, 374783, 365411, 316031, 262111, 196583, 72223, 60901, 54167, 39503, 31231, 19751, 16381, 14207, 7103, 4937, 4513, 4391, 2927, 2663, 1951, 1151, 1097, 887, 617, 487, 443, 383, 191, 127, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked5 : chunkSearch [] 352 chunkX5 chunkY5 786431 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 786431 → False := by
  apply chunk_sound C [] ?_ 352 chunkX5 chunkY5 786431 chunkChecked5
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 6: 15811 search states, depth 117.
private def chunkX6 : List ℕ := [131071, 24571, 8191, 6143, 823, 103, 61, 37, 31, 19, 13, 7, 5]
private def chunkY6 : List ℕ := [374783, 365411, 316031, 262111, 196583, 72223, 60901, 54167, 39503, 31231, 19751, 16381, 14207, 7103, 4937, 4513, 4391, 2927, 2663, 1951, 1151, 1097, 887, 617, 487, 443, 383, 191, 127, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked6 : chunkSearch [(chunkX4, chunkY4, 974431), (chunkX5, chunkY5, 786431)] 352 chunkX6 chunkY6 499711 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 499711 → False := by
  apply chunk_sound C [(chunkX4, chunkY4, 974431), (chunkX5, chunkY5, 786431)] ?_ 352 chunkX6 chunkY6 499711 chunkChecked6
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill4 C
  · exact chunkKill5 C

-- Chunk 7: 20494 search states, depth 129.
private def chunkX7 : List ℕ := [8191, 6143, 823, 103, 61, 37, 31, 19, 13, 7, 5]
private def chunkY7 : List ℕ := [19751, 16381, 14207, 7103, 4937, 4513, 4391, 2927, 2663, 1951, 1151, 1097, 887, 617, 487, 443, 383, 191, 127, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked7 : chunkSearch [(chunkX6, chunkY6, 499711)] 352 chunkX7 chunkY7 24571 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 24571 → False := by
  apply chunk_sound C [(chunkX6, chunkY6, 499711)] ?_ 352 chunkX7 chunkY7 24571 chunkChecked7
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill6 C

-- Chunk 8: 20689 search states, depth 100.
private def chunkX8 : List ℕ := [823, 103, 61, 37, 31, 19, 13, 7, 5]
private def chunkY8 : List ℕ := [4513, 4391, 2927, 2663, 1951, 1151, 1097, 887, 617, 487, 443, 383, 191, 127, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked8 : chunkSearch [(chunkX7, chunkY7, 24571)] 352 chunkX8 chunkY8 4937 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 4937 → False := by
  apply chunk_sound C [(chunkX7, chunkY7, 24571)] ?_ 352 chunkX8 chunkY8 4937 chunkChecked8
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill7 C

-- Chunk 9: 16599 search states, depth 114.
private def chunkX9 : List ℕ := [8191, 311, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY9 : List ℕ := [31231, 16381, 15493, 14207, 9397, 7103, 6143, 4513, 2927, 1951, 1523, 887, 761, 487, 443, 383, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked9 : chunkSearch [] 352 chunkX9 chunkY9 37591 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 37591 → False := by
  apply chunk_sound C [] ?_ 352 chunkX9 chunkY9 37591 chunkChecked9
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 10: 17744 search states, depth 123.
private def chunkX10 : List ℕ := [1531, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY10 : List ℕ := [14207, 9397, 8191, 7103, 6343, 6143, 4513, 3847, 3301, 3061, 2927, 1951, 1663, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked10 : chunkSearch [] 352 chunkX10 chunkY10 15391 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 15391 → False := by
  apply chunk_sound C [] ?_ 352 chunkX10 chunkY10 15391 chunkChecked10
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 11: 19784 search states, depth 143.
private def chunkX11 : List ℕ := [31231, 8191, 1663, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY11 : List ℕ := [98047, 79823, 48767, 37591, 36767, 16381, 15493, 14207, 9397, 7103, 6143, 4513, 2927, 2297, 1951, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked11 : chunkSearch [] 352 chunkX11 chunkY11 131071 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 131071 → False := by
  apply chunk_sound C [] ?_ 352 chunkX11 chunkY11 131071 chunkChecked11
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 12: 16369 search states, depth 95.
private def chunkX12 : List ℕ := [1048573, 524287, 262111, 131071, 37591, 8191, 1663, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY12 : List ℕ := [4194271, 3405823, 2242847, 1568767, 1495231, 1121423, 786431, 524221, 499711, 374783, 196583, 140177, 98047, 79823, 75181, 36767, 31231, 16381, 15493, 14207, 9397, 7103, 6143, 4513, 2927, 2297, 1951, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked12 : chunkSearch [] 352 chunkX12 chunkY12 4811647 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 4811647 → False := by
  apply chunk_sound C [] ?_ 352 chunkX12 chunkY12 4811647 chunkChecked12
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 13: 15209 search states, depth 70.
private def chunkX13 : List ℕ := [524287, 262111, 131071, 37591, 8191, 1663, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY13 : List ℕ := [1121423, 1048573, 786431, 524221, 499711, 374783, 196583, 140177, 98047, 79823, 75181, 36767, 31231, 16381, 15493, 14207, 9397, 7103, 6143, 4513, 2927, 2297, 1951, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked13 : chunkSearch [] 352 chunkX13 chunkY13 1495231 = true := by
  decide +kernel
private theorem chunkKill13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX13 chunkY13 1495231 → False := by
  apply chunk_sound C [] ?_ 352 chunkX13 chunkY13 1495231 chunkChecked13
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 14: 17764 search states, depth 73.
private def chunkX14 : List ℕ := [131071, 37591, 8191, 1663, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY14 : List ℕ := [374783, 262111, 196583, 140177, 98047, 79823, 75181, 36767, 31231, 16381, 15493, 14207, 9397, 7103, 6143, 4513, 2927, 2297, 1951, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked14 : chunkSearch [] 352 chunkX14 chunkY14 499711 = true := by
  decide +kernel
private theorem chunkKill14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX14 chunkY14 499711 → False := by
  apply chunk_sound C [] ?_ 352 chunkX14 chunkY14 499711 chunkChecked14
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 15: 17718 search states, depth 75.
private def chunkX15 : List ℕ := [37591, 8191, 1663, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY15 : List ℕ := [79823, 75181, 36767, 31231, 16381, 15493, 14207, 9397, 7103, 6143, 4513, 2927, 2297, 1951, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked15 : chunkSearch [(chunkX12, chunkY12, 4811647), (chunkX13, chunkY13, 1495231), (chunkX14, chunkY14, 499711)] 352 chunkX15 chunkY15 98047 = true := by
  decide +kernel
private theorem chunkKill15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX15 chunkY15 98047 → False := by
  apply chunk_sound C [(chunkX12, chunkY12, 4811647), (chunkX13, chunkY13, 1495231), (chunkX14, chunkY14, 499711)] ?_ 352 chunkX15 chunkY15 98047 chunkChecked15
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill12 C
  · exact chunkKill13 C
  · exact chunkKill14 C

-- Chunk 16: 21278 search states, depth 77.
private def chunkX16 : List ℕ := [8191, 1663, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY16 : List ℕ := [31231, 16381, 15493, 14207, 9397, 7103, 6143, 4513, 2927, 2297, 1951, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked16 : chunkSearch [(chunkX15, chunkY15, 98047)] 352 chunkX16 chunkY16 36767 = true := by
  decide +kernel
private theorem chunkKill16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX16 chunkY16 36767 → False := by
  apply chunk_sound C [(chunkX15, chunkY15, 98047)] ?_ 352 chunkX16 chunkY16 36767 chunkChecked16
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill15 C

-- Chunk 17: 18182 search states, depth 80.
private def chunkX17 : List ℕ := [131071, 61561, 30781, 15391, 8191, 1951, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY17 : List ℕ := [196583, 195071, 123121, 98047, 48767, 36767, 16381, 15607, 14207, 9397, 7103, 6143, 3847, 3301, 2297, 1663, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked17 : chunkSearch [] 352 chunkX17 chunkY17 249727 = true := by
  decide +kernel
private theorem chunkKill17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX17 chunkY17 249727 → False := by
  apply chunk_sound C [] ?_ 352 chunkX17 chunkY17 249727 chunkChecked17
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 18: 15678 search states, depth 80.
private def chunkX18 : List ℕ := [61561, 30781, 15391, 8191, 1951, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY18 : List ℕ := [98047, 48767, 36767, 16381, 15607, 14207, 9397, 7103, 6143, 3847, 3301, 2297, 1663, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked18 : chunkSearch [(chunkX17, chunkY17, 249727)] 352 chunkX18 chunkY18 123121 = true := by
  decide +kernel
private theorem chunkKill18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX18 chunkY18 123121 → False := by
  apply chunk_sound C [(chunkX17, chunkY17, 249727)] ?_ 352 chunkX18 chunkY18 123121 chunkChecked18
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill17 C

-- Chunk 19: 18485 search states, depth 106.
private def chunkX19 : List ℕ := [131071, 98047, 75181, 37591, 15607, 8191, 1951, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY19 : List ℕ := [196583, 59747, 36767, 29873, 23087, 16381, 15391, 14207, 9397, 7103, 6143, 3847, 3301, 2297, 1663, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked19 : chunkSearch [] 352 chunkX19 chunkY19 262111 = true := by
  decide +kernel
private theorem chunkKill19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX19 chunkY19 262111 → False := by
  apply chunk_sound C [] ?_ 352 chunkX19 chunkY19 262111 chunkChecked19
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 20: 15361 search states, depth 90.
private def chunkX20 : List ℕ := [15607, 8191, 1951, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY20 : List ℕ := [16381, 15391, 14207, 9397, 7103, 6143, 3847, 3301, 2297, 1663, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked20 : chunkSearch [(chunkX19, chunkY19, 262111)] 352 chunkX20 chunkY20 23087 = true := by
  decide +kernel
private theorem chunkKill20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX20 chunkY20 23087 → False := by
  apply chunk_sound C [(chunkX19, chunkY19, 262111)] ?_ 352 chunkX20 chunkY20 23087 chunkChecked20
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill19 C

-- Chunk 21: 25922 search states, depth 122.
private def chunkX21 : List ℕ := [8191, 1951, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY21 : List ℕ := [14207, 9397, 7103, 6143, 3847, 3301, 2297, 1663, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked21 : chunkSearch [(chunkX18, chunkY18, 123121), (chunkX20, chunkY20, 23087)] 352 chunkX21 chunkY21 15391 = true := by
  decide +kernel
private theorem chunkKill21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX21 chunkY21 15391 → False := by
  apply chunk_sound C [(chunkX18, chunkY18, 123121), (chunkX20, chunkY20, 23087)] ?_ 352 chunkX21 chunkY21 15391 chunkChecked21
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill18 C
  · exact chunkKill20 C

-- Chunk 22: 18124 search states, depth 83.
private def chunkX22 : List ℕ := [1951, 383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY22 : List ℕ := [7103, 6143, 3847, 3301, 2297, 1663, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked22 : chunkSearch [(chunkX21, chunkY21, 15391)] 352 chunkX22 chunkY22 8191 = true := by
  decide +kernel
private theorem chunkKill22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX22 chunkY22 8191 → False := by
  apply chunk_sound C [(chunkX21, chunkY21, 15391)] ?_ 352 chunkX22 chunkY22 8191 chunkChecked22
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill21 C

-- Chunk 23: 16713 search states, depth 112.
private def chunkX23 : List ℕ := [383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY23 : List ℕ := [1951, 1663, 1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked23 : chunkSearch [] 352 chunkX23 chunkY23 2297 = true := by
  decide +kernel
private theorem chunkKill23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX23 chunkY23 2297 → False := by
  apply chunk_sound C [] ?_ 352 chunkX23 chunkY23 2297 chunkChecked23
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 24: 17399 search states, depth 94.
private def chunkX24 : List ℕ := [383, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY24 : List ℕ := [1531, 1523, 887, 761, 487, 443, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked24 : chunkSearch [(chunkX11, chunkY11, 131071), (chunkX16, chunkY16, 36767), (chunkX22, chunkY22, 8191), (chunkX23, chunkY23, 2297)] 352 chunkX24 chunkY24 1663 = true := by
  decide +kernel
private theorem chunkKill24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX24 chunkY24 1663 → False := by
  apply chunk_sound C [(chunkX11, chunkY11, 131071), (chunkX16, chunkY16, 36767), (chunkX22, chunkY22, 8191), (chunkX23, chunkY23, 2297)] ?_ 352 chunkX24 chunkY24 1663 chunkChecked24
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill11 C
  · exact chunkKill16 C
  · exact chunkKill22 C
  · exact chunkKill23 C

-- Chunk 25: 21831 search states, depth 95.
private def chunkX25 : List ℕ := [443, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY25 : List ℕ := [1523, 761, 487, 383, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked25 : chunkSearch [] 352 chunkX25 chunkY25 1663 = true := by
  decide +kernel
private theorem chunkKill25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX25 chunkY25 1663 → False := by
  apply chunk_sound C [] ?_ 352 chunkX25 chunkY25 1663 chunkChecked25
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 26: 15164 search states, depth 216.
private def chunkX26 : List ℕ := [8191, 887, 487, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY26 : List ℕ := [15583, 6143, 5843, 3547, 3301, 1663, 1523, 761, 467, 443, 383, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked26 : chunkSearch [] 352 chunkX26 chunkY26 16381 = true := by
  decide +kernel
private theorem chunkKill26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX26 chunkY26 16381 → False := by
  apply chunk_sound C [] ?_ 352 chunkX26 chunkY26 16381 chunkChecked26
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 27: 16677 search states, depth 81.
private def chunkX27 : List ℕ := [487, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY27 : List ℕ := [1151, 887, 761, 467, 443, 383, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked27 : chunkSearch [] 352 chunkX27 chunkY27 1523 = true := by
  decide +kernel
private theorem chunkKill27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX27 chunkY27 1523 → False := by
  apply chunk_sound C [] ?_ 352 chunkX27 chunkY27 1523 chunkChecked27
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 28: 20381 search states, depth 169.
private def chunkX28 : List ℕ := [487, 127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY28 : List ℕ := [761, 467, 443, 383, 311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked28 : chunkSearch [(chunkX26, chunkY26, 16381), (chunkX27, chunkY27, 1523)] 352 chunkX28 chunkY28 887 = true := by
  decide +kernel
private theorem chunkKill28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX28 chunkY28 887 → False := by
  apply chunk_sound C [(chunkX26, chunkY26, 16381), (chunkX27, chunkY27, 1523)] ?_ 352 chunkX28 chunkY28 887 chunkChecked28
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill26 C
  · exact chunkKill27 C

-- Chunk 29: 21673 search states, depth 112.
private def chunkX29 : List ℕ := [127, 61, 37, 31, 19, 13, 7, 5]
private def chunkY29 : List ℕ := [311, 233, 191, 103, 73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked29 : chunkSearch [(chunkX10, chunkY10, 15391), (chunkX24, chunkY24, 1663), (chunkX25, chunkY25, 1663), (chunkX28, chunkY28, 887)] 352 chunkX29 chunkY29 383 = true := by
  decide +kernel
private theorem chunkKill29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX29 chunkY29 383 → False := by
  apply chunk_sound C [(chunkX10, chunkY10, 15391), (chunkX24, chunkY24, 1663), (chunkX25, chunkY25, 1663), (chunkX28, chunkY28, 887)] ?_ 352 chunkX29 chunkY29 383 chunkChecked29
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill10 C
  · exact chunkKill24 C
  · exact chunkKill25 C
  · exact chunkKill28 C

-- Chunk 30: 26583 search states, depth 113.
private def chunkX30 : List ℕ := [61, 37, 31, 19, 13, 7, 5]
private def chunkY30 : List ℕ := [73, 71, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked30 : chunkSearch [(chunkX8, chunkY8, 4937), (chunkX9, chunkY9, 37591), (chunkX29, chunkY29, 383)] 352 chunkX30 chunkY30 103 = true := by
  decide +kernel
private theorem chunkKill30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX30 chunkY30 103 → False := by
  apply chunk_sound C [(chunkX8, chunkY8, 4937), (chunkX9, chunkY9, 37591), (chunkX29, chunkY29, 383)] ?_ 352 chunkX30 chunkY30 103 chunkChecked30
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill8 C
  · exact chunkKill9 C
  · exact chunkKill29 C

-- Chunk 31: 17955 search states, depth 85.
private def chunkX31 : List ℕ := [1048447, 524287, 131071, 8191, 3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY31 : List ℕ := [1048573, 786431, 720947, 335507, 316031, 262111, 196583, 149503, 126943, 120157, 98047, 39503, 36767, 28031, 23801, 19751, 16381, 9343, 7933, 6143, 4937, 2297, 1531, 1487, 991, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked31 : chunkSearch [] 352 chunkX31 chunkY31 1568767 = true := by
  decide +kernel
private theorem chunkKill31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX31 chunkY31 1568767 → False := by
  apply chunk_sound C [] ?_ 352 chunkX31 chunkY31 1568767 chunkChecked31
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 32: 19846 search states, depth 134.
private def chunkX32 : List ℕ := [524287, 131071, 8191, 3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY32 : List ℕ := [786431, 720947, 335507, 316031, 262111, 196583, 149503, 126943, 120157, 98047, 39503, 36767, 28031, 23801, 19751, 16381, 9343, 7933, 6143, 4937, 2297, 1531, 1487, 991, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked32 : chunkSearch [(chunkX31, chunkY31, 1568767)] 352 chunkX32 chunkY32 1048447 = true := by
  decide +kernel
private theorem chunkKill32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX32 chunkY32 1048447 → False := by
  apply chunk_sound C [(chunkX31, chunkY31, 1568767)] ?_ 352 chunkX32 chunkY32 1048447 chunkChecked32
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill31 C

-- Chunk 33: 15784 search states, depth 107.
private def chunkX33 : List ℕ := [131071, 8191, 3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY33 : List ℕ := [196583, 149503, 126943, 120157, 98047, 39503, 36767, 28031, 23801, 19751, 16381, 9343, 7933, 6143, 4937, 2297, 1531, 1487, 991, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked33 : chunkSearch [(chunkX32, chunkY32, 1048447)] 352 chunkX33 chunkY33 262111 = true := by
  decide +kernel
private theorem chunkKill33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX33 chunkY33 262111 → False := by
  apply chunk_sound C [(chunkX32, chunkY32, 1048447)] ?_ 352 chunkX33 chunkY33 262111 chunkChecked33
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill32 C

-- Chunk 34: 15814 search states, depth 93.
private def chunkX34 : List ℕ := [3967, 823, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY34 : List ℕ := [6143, 4937, 2297, 1531, 1487, 991, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked34 : chunkSearch [(chunkX33, chunkY33, 262111)] 352 chunkX34 chunkY34 7933 = true := by
  decide +kernel
private theorem chunkKill34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX34 chunkY34 7933 → False := by
  apply chunk_sound C [(chunkX33, chunkY33, 262111)] ?_ 352 chunkX34 chunkY34 7933 chunkChecked34
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill33 C

-- Chunk 35: 15672 search states, depth 86.
private def chunkX35 : List ℕ := [16381, 8191, 6121, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY35 : List ℕ := [79103, 39551, 28031, 23801, 13183, 12241, 9887, 9343, 7933, 6143, 4943, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked35 : chunkSearch [] 352 chunkX35 chunkY35 90227 = true := by
  decide +kernel
private theorem chunkKill35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX35 chunkY35 90227 → False := by
  apply chunk_sound C [] ?_ 352 chunkX35 chunkY35 90227 chunkChecked35
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 36: 21030 search states, depth 95.
private def chunkX36 : List ℕ := [6121, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY36 : List ℕ := [7933, 6143, 4943, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked36 : chunkSearch [(chunkX35, chunkY35, 90227)] 352 chunkX36 chunkY36 8191 = true := by
  decide +kernel
private theorem chunkKill36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX36 chunkY36 8191 → False := by
  apply chunk_sound C [(chunkX35, chunkY35, 90227)] ?_ 352 chunkX36 chunkY36 8191 chunkChecked36
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill35 C

-- Chunk 37: 17097 search states, depth 112.
private def chunkX37 : List ℕ := [8191, 7933, 3967, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY37 : List ℕ := [6143, 6121, 4943, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked37 : chunkSearch [] 352 chunkX37 chunkY37 9343 = true := by
  decide +kernel
private theorem chunkKill37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX37 chunkY37 9343 → False := by
  apply chunk_sound C [] ?_ 352 chunkX37 chunkY37 9343 chunkChecked37
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 38: 23255 search states, depth 84.
private def chunkX38 : List ℕ := [131071, 13183, 12241, 8191, 6143, 6121, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY38 : List ℕ := [149503, 97927, 63487, 24571, 24481, 16381, 9343, 4943, 3967, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked38 : chunkSearch [] 352 chunkX38 chunkY38 253951 = true := by
  decide +kernel
private theorem chunkKill38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX38 chunkY38 253951 → False := by
  apply chunk_sound C [] ?_ 352 chunkX38 chunkY38 253951 chunkChecked38
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 39: 15797 search states, depth 77.
private def chunkX39 : List ℕ := [16381, 12241, 8191, 6143, 6121, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY39 : List ℕ := [24571, 24481, 13183, 9343, 4943, 3967, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked39 : chunkSearch [] 352 chunkX39 chunkY39 63487 = true := by
  decide +kernel
private theorem chunkKill39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX39 chunkY39 63487 → False := by
  apply chunk_sound C [] ?_ 352 chunkX39 chunkY39 63487 chunkChecked39
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 40: 15529 search states, depth 82.
private def chunkX40 : List ℕ := [12241, 8191, 6143, 6121, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY40 : List ℕ := [16381, 13183, 9343, 4943, 3967, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked40 : chunkSearch [] 352 chunkX40 chunkY40 24481 = true := by
  decide +kernel
private theorem chunkKill40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX40 chunkY40 24481 → False := by
  apply chunk_sound C [] ?_ 352 chunkX40 chunkY40 24481 chunkChecked40
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 41: 17686 search states, depth 83.
private def chunkX41 : List ℕ := [8191, 6143, 6121, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY41 : List ℕ := [4943, 3967, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked41 : chunkSearch [(chunkX38, chunkY38, 253951), (chunkX39, chunkY39, 63487), (chunkX40, chunkY40, 24481)] 352 chunkX41 chunkY41 9343 = true := by
  decide +kernel
private theorem chunkKill41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX41 chunkY41 9343 → False := by
  apply chunk_sound C [(chunkX38, chunkY38, 253951), (chunkX39, chunkY39, 63487), (chunkX40, chunkY40, 24481)] ?_ 352 chunkX41 chunkY41 9343 chunkChecked41
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill38 C
  · exact chunkKill39 C
  · exact chunkKill40 C

-- Chunk 42: 16634 search states, depth 129.
private def chunkX42 : List ℕ := [6121, 3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY42 : List ℕ := [4943, 3967, 1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked42 : chunkSearch [(chunkX41, chunkY41, 9343)] 352 chunkX42 chunkY42 6143 = true := by
  decide +kernel
private theorem chunkKill42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX42 chunkY42 6143 → False := by
  apply chunk_sound C [(chunkX41, chunkY41, 9343)] ?_ 352 chunkX42 chunkY42 6143 chunkChecked42
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill41 C

-- Chunk 43: 24973 search states, depth 85.
private def chunkX43 : List ℕ := [3061, 1531, 383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY43 : List ℕ := [1487, 991, 823, 743, 617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked43 : chunkSearch [(chunkX36, chunkY36, 8191), (chunkX37, chunkY37, 9343), (chunkX42, chunkY42, 6143)] 352 chunkX43 chunkY43 3967 = true := by
  decide +kernel
private theorem chunkKill43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX43 chunkY43 3967 → False := by
  apply chunk_sound C [(chunkX36, chunkY36, 8191), (chunkX37, chunkY37, 9343), (chunkX42, chunkY42, 6143)] ?_ 352 chunkX43 chunkY43 3967 chunkChecked43
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill36 C
  · exact chunkKill37 C
  · exact chunkKill42 C

-- Chunk 44: 20434 search states, depth 86.
private def chunkX44 : List ℕ := [383, 103, 73, 37, 31, 19, 13, 7, 5]
private def chunkY44 : List ℕ := [617, 191, 127, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked44 : chunkSearch [(chunkX34, chunkY34, 7933), (chunkX43, chunkY43, 3967)] 352 chunkX44 chunkY44 743 = true := by
  decide +kernel
private theorem chunkKill44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX44 chunkY44 743 → False := by
  apply chunk_sound C [(chunkX34, chunkY34, 7933), (chunkX43, chunkY43, 3967)] ?_ 352 chunkX44 chunkY44 743 chunkChecked44
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill34 C
  · exact chunkKill43 C

-- Chunk 45: 19910 search states, depth 158.
private def chunkX45 : List ℕ := [8126431, 4194271, 524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY45 : List ℕ := [16777183, 16252861, 12482321, 9388031, 6758431, 4657343, 3405823, 3145721, 3047411, 1905797, 1689607, 1270531, 1048573, 786431, 780287, 582167, 507901, 393143, 388111, 195071, 95231, 79823, 74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked45 : chunkSearch [] 352 chunkX45 chunkY45 33548287 = true := by
  decide +kernel
private theorem chunkKill45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX45 chunkY45 33548287 → False := by
  apply chunk_sound C [] ?_ 352 chunkX45 chunkY45 33548287 chunkChecked45
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 46: 15688 search states, depth 197.
private def chunkX46 : List ℕ := [4194271, 524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY46 : List ℕ := [4657343, 3405823, 3145721, 3047411, 1905797, 1689607, 1270531, 1048573, 786431, 780287, 582167, 507901, 393143, 388111, 195071, 95231, 79823, 74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked46 : chunkSearch [(chunkX45, chunkY45, 33548287)] 352 chunkX46 chunkY46 6758431 = true := by
  decide +kernel
private theorem chunkKill46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX46 chunkY46 6758431 → False := by
  apply chunk_sound C [(chunkX45, chunkY45, 33548287)] ?_ 352 chunkX46 chunkY46 6758431 chunkChecked46
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill45 C

-- Chunk 47: 16311 search states, depth 113.
private def chunkX47 : List ℕ := [524287, 253951, 149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY47 : List ℕ := [3145721, 3047411, 1905797, 1689607, 1270531, 1048573, 786431, 780287, 582167, 507901, 393143, 388111, 195071, 95231, 79823, 74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked47 : chunkSearch [(chunkX46, chunkY46, 6758431)] 352 chunkX47 chunkY47 3405823 = true := by
  decide +kernel
private theorem chunkKill47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX47 chunkY47 3405823 → False := by
  apply chunk_sound C [(chunkX46, chunkY46, 6758431)] ?_ 352 chunkX47 chunkY47 3405823 chunkChecked47
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill46 C

-- Chunk 48: 18562 search states, depth 76.
private def chunkX48 : List ℕ := [149503, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY48 : List ℕ := [195071, 95231, 79823, 74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked48 : chunkSearch [(chunkX47, chunkY47, 3405823)] 352 chunkX48 chunkY48 253951 = true := by
  decide +kernel
private theorem chunkKill48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX48 chunkY48 253951 → False := by
  apply chunk_sound C [(chunkX47, chunkY47, 3405823)] ?_ 352 chunkX48 chunkY48 253951 chunkChecked48
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill47 C

-- Chunk 49: 17882 search states, depth 98.
private def chunkX49 : List ℕ := [242797, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY49 : List ℕ := [223087, 195071, 149503, 95231, 79823, 74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked49 : chunkSearch [] 352 chunkX49 chunkY49 253951 = true := by
  decide +kernel
private theorem chunkKill49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX49 chunkY49 253951 → False := by
  apply chunk_sound C [] ?_ 352 chunkX49 chunkY49 253951 chunkChecked49
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 50: 15398 search states, depth 96.
private def chunkX50 : List ℕ := [388111, 253951, 131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY50 : List ℕ := [393143, 242797, 223087, 195071, 149503, 95231, 79823, 74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked50 : chunkSearch [] 352 chunkX50 chunkY50 507901 = true := by
  decide +kernel
private theorem chunkKill50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX50 chunkY50 507901 → False := by
  apply chunk_sound C [] ?_ 352 chunkX50 chunkY50 507901 chunkChecked50
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 51: 15959 search states, depth 76.
private def chunkX51 : List ℕ := [131071, 16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY51 : List ℕ := [195071, 149503, 95231, 79823, 74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked51 : chunkSearch [(chunkX49, chunkY49, 253951), (chunkX50, chunkY50, 507901)] 352 chunkX51 chunkY51 223087 = true := by
  decide +kernel
private theorem chunkKill51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX51 chunkY51 223087 → False := by
  apply chunk_sound C [(chunkX49, chunkY49, 253951), (chunkX50, chunkY50, 507901)] ?_ 352 chunkX51 chunkY51 223087 chunkChecked51
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill49 C
  · exact chunkKill50 C

-- Chunk 52: 16124 search states, depth 92.
private def chunkX52 : List ℕ := [16381, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY52 : List ℕ := [74167, 63487, 54311, 48767, 36671, 28031, 18541, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked52 : chunkSearch [(chunkX48, chunkY48, 253951), (chunkX51, chunkY51, 223087)] 352 chunkX52 chunkY52 79823 = true := by
  decide +kernel
private theorem chunkKill52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX52 chunkY52 79823 → False := by
  apply chunk_sound C [(chunkX48, chunkY48, 253951), (chunkX51, chunkY51, 223087)] ?_ 352 chunkX52 chunkY52 79823 chunkChecked52
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill48 C
  · exact chunkKill51 C

-- Chunk 53: 17712 search states, depth 94.
private def chunkX53 : List ℕ := [524287, 131071, 63487, 18541, 8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY53 : List ℕ := [786431, 262111, 196583, 79823, 36671, 16381, 13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked53 : chunkSearch [] 352 chunkX53 chunkY53 1048447 = true := by
  decide +kernel
private theorem chunkKill53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX53 chunkY53 1048447 → False := by
  apply chunk_sound C [] ?_ 352 chunkX53 chunkY53 1048447 chunkChecked53
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 54: 21185 search states, depth 97.
private def chunkX54 : List ℕ := [8191, 1663, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY54 : List ℕ := [13577, 11903, 9343, 7873, 6143, 4583, 3967, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked54 : chunkSearch [(chunkX52, chunkY52, 79823), (chunkX53, chunkY53, 1048447)] 352 chunkX54 chunkY54 16381 = true := by
  decide +kernel
private theorem chunkKill54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX54 chunkY54 16381 → False := by
  apply chunk_sound C [(chunkX52, chunkY52, 79823), (chunkX53, chunkY53, 1048447)] ?_ 352 chunkX54 chunkY54 16381 chunkChecked54
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill52 C
  · exact chunkKill53 C

-- Chunk 55: 17500 search states, depth 93.
private def chunkX55 : List ℕ := [8191, 3967, 3301, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY55 : List ℕ := [7933, 6143, 4583, 2417, 1663, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked55 : chunkSearch [] 352 chunkX55 chunkY55 9343 = true := by
  decide +kernel
private theorem chunkKill55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX55 chunkY55 9343 → False := by
  apply chunk_sound C [] ?_ 352 chunkX55 chunkY55 9343 chunkChecked55
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 56: 16944 search states, depth 83.
private def chunkX56 : List ℕ := [8191, 7933, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY56 : List ℕ := [7591, 5693, 4583, 3301, 2417, 1663, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked56 : chunkSearch [] 352 chunkX56 chunkY56 9343 = true := by
  decide +kernel
private theorem chunkKill56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX56 chunkY56 9343 → False := by
  apply chunk_sound C [] ?_ 352 chunkX56 chunkY56 9343 chunkChecked56
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 57: 21532 search states, depth 91.
private def chunkX57 : List ℕ := [8191, 6143, 3967, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY57 : List ℕ := [7933, 7591, 5693, 4583, 3301, 2417, 1663, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked57 : chunkSearch [] 352 chunkX57 chunkY57 9343 = true := by
  decide +kernel
private theorem chunkKill57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX57 chunkY57 9343 → False := by
  apply chunk_sound C [] ?_ 352 chunkX57 chunkY57 9343 chunkChecked57
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 58: 20808 search states, depth 86.
private def chunkX58 : List ℕ := [3967, 191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY58 : List ℕ := [3301, 2417, 1663, 1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked58 : chunkSearch [(chunkX56, chunkY56, 9343), (chunkX57, chunkY57, 9343)] 352 chunkX58 chunkY58 4583 = true := by
  decide +kernel
private theorem chunkKill58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX58 chunkY58 4583 → False := by
  apply chunk_sound C [(chunkX56, chunkY56, 9343), (chunkX57, chunkY57, 9343)] ?_ 352 chunkX58 chunkY58 4583 chunkChecked58
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill56 C
  · exact chunkKill57 C

-- Chunk 59: 19449 search states, depth 85.
private def chunkX59 : List ℕ := [191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY59 : List ℕ := [1523, 1487, 991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked59 : chunkSearch [(chunkX54, chunkY54, 16381), (chunkX55, chunkY55, 9343), (chunkX58, chunkY58, 4583)] 352 chunkX59 chunkY59 1663 = true := by
  decide +kernel
private theorem chunkKill59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX59 chunkY59 1663 → False := by
  apply chunk_sound C [(chunkX54, chunkY54, 16381), (chunkX55, chunkY55, 9343), (chunkX58, chunkY58, 4583)] ?_ 352 chunkX59 chunkY59 1663 chunkChecked59
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill54 C
  · exact chunkKill55 C
  · exact chunkKill58 C

-- Chunk 60: 20521 search states, depth 146.
private def chunkX60 : List ℕ := [191, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY60 : List ℕ := [991, 761, 743, 383, 311, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked60 : chunkSearch [(chunkX59, chunkY59, 1663)] 352 chunkX60 chunkY60 1487 = true := by
  decide +kernel
private theorem chunkKill60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX60 chunkY60 1487 → False := by
  apply chunk_sound C [(chunkX59, chunkY59, 1663)] ?_ 352 chunkX60 chunkY60 1487 chunkChecked60
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill59 C

-- Chunk 61: 24260 search states, depth 94.
private def chunkX61 : List ℕ := [8191, 6121, 3061, 1663, 1531, 743, 383, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY61 : List ℕ := [2971, 311, 233, 191, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked61 : chunkSearch [] 352 chunkX61 chunkY61 9343 = true := by
  decide +kernel
private theorem chunkKill61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX61 chunkY61 9343 → False := by
  apply chunk_sound C [] ?_ 352 chunkX61 chunkY61 9343 chunkChecked61
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 62: 15233 search states, depth 81.
private def chunkX62 : List ℕ := [12241, 8191, 6121, 3301, 3061, 2971, 1531, 743, 383, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY62 : List ℕ := [9343, 1663, 311, 233, 191, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked62 : chunkSearch [] 352 chunkX62 chunkY62 16381 = true := by
  decide +kernel
private theorem chunkKill62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX62 chunkY62 16381 → False := by
  apply chunk_sound C [] ?_ 352 chunkX62 chunkY62 16381 chunkChecked62
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 63: 24888 search states, depth 101.
private def chunkX63 : List ℕ := [991, 383, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY63 : List ℕ := [761, 743, 311, 233, 191, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked63 : chunkSearch [] 352 chunkX63 chunkY63 1523 = true := by
  decide +kernel
private theorem chunkKill63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX63 chunkY63 1523 → False := by
  apply chunk_sound C [] ?_ 352 chunkX63 chunkY63 1523 chunkChecked63
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 64: 16680 search states, depth 98.
private def chunkX64 : List ℕ := [383, 127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY64 : List ℕ := [743, 311, 233, 191, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked64 : chunkSearch [(chunkX63, chunkY63, 1523)] 352 chunkX64 chunkY64 761 = true := by
  decide +kernel
private theorem chunkKill64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX64 chunkY64 761 → False := by
  apply chunk_sound C [(chunkX63, chunkY63, 1523)] ?_ 352 chunkX64 chunkY64 761 chunkChecked64
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill63 C

-- Chunk 65: 22677 search states, depth 92.
private def chunkX65 : List ℕ := [127, 73, 37, 31, 19, 13, 7, 5]
private def chunkY65 : List ℕ := [233, 191, 103, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked65 : chunkSearch [(chunkX61, chunkY61, 9343), (chunkX62, chunkY62, 16381), (chunkX64, chunkY64, 761)] 352 chunkX65 chunkY65 311 = true := by
  decide +kernel
private theorem chunkKill65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX65 chunkY65 311 → False := by
  apply chunk_sound C [(chunkX61, chunkY61, 9343), (chunkX62, chunkY62, 16381), (chunkX64, chunkY64, 761)] ?_ 352 chunkX65 chunkY65 311 chunkChecked65
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill61 C
  · exact chunkKill62 C
  · exact chunkKill64 C

-- Chunk 66: 17775 search states, depth 85.
private def chunkX66 : List ℕ := [1531, 823, 383, 191, 127, 103, 37, 31, 19, 13, 7, 5]
private def chunkY66 : List ℕ := [3061, 2293, 991, 73, 71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked66 : chunkSearch [] 352 chunkX66 chunkY66 3967 = true := by
  decide +kernel
private theorem chunkKill66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX66 chunkY66 3967 → False := by
  apply chunk_sound C [] ?_ 352 chunkX66 chunkY66 3967 chunkChecked66
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 67: 16202 search states, depth 98.
private def chunkX67 : List ℕ := [37, 31, 19, 13, 7, 5]
private def chunkY67 : List ℕ := [71, 61, 47, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked67 : chunkSearch [(chunkX44, chunkY44, 743), (chunkX60, chunkY60, 1487), (chunkX65, chunkY65, 311), (chunkX66, chunkY66, 3967)] 352 chunkX67 chunkY67 73 = true := by
  decide +kernel
private theorem chunkKill67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX67 chunkY67 73 → False := by
  apply chunk_sound C [(chunkX44, chunkY44, 743), (chunkX60, chunkY60, 1487), (chunkX65, chunkY65, 311), (chunkX66, chunkY66, 3967)] ?_ 352 chunkX67 chunkY67 73 chunkChecked67
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill44 C
  · exact chunkKill60 C
  · exact chunkKill65 C
  · exact chunkKill66 C

-- Chunk 68: 22131 search states, depth 97.
private def chunkX68 : List ℕ := [8191, 6143, 4831, 151, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY68 : List ℕ := [13183, 11467, 9661, 4943, 3623, 2927, 1951, 1811, 823, 751, 617, 563, 487, 383, 281, 191, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked68 : chunkSearch [] 352 chunkX68 chunkY68 16381 = true := by
  decide +kernel
private theorem chunkKill68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX68 chunkY68 16381 → False := by
  apply chunk_sound C [] ?_ 352 chunkX68 chunkY68 16381 chunkChecked68
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 69: 15542 search states, depth 81.
private def chunkX69 : List ℕ := [151, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY69 : List ℕ := [3623, 2927, 1951, 1811, 823, 751, 617, 563, 487, 383, 281, 191, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked69 : chunkSearch [(chunkX68, chunkY68, 16381)] 352 chunkX69 chunkY69 4831 = true := by
  decide +kernel
private theorem chunkKill69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX69 chunkY69 4831 → False := by
  apply chunk_sound C [(chunkX68, chunkY68, 16381)] ?_ 352 chunkX69 chunkY69 4831 chunkChecked69
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill68 C

-- Chunk 70: 16365 search states, depth 80.
private def chunkX70 : List ℕ := [8191, 1531, 607, 487, 383, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY70 : List ℕ := [13183, 3061, 1213, 823, 751, 281, 227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked70 : chunkSearch [] 352 chunkX70 chunkY70 15583 = true := by
  decide +kernel
private theorem chunkKill70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX70 chunkY70 15583 → False := by
  apply chunk_sound C [] ?_ 352 chunkX70 chunkY70 15583 chunkChecked70
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 71: 15637 search states, depth 92.
private def chunkX71 : List ℕ := [1531, 751, 487, 383, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY71 : List ℕ := [823, 607, 281, 227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked71 : chunkSearch [] 352 chunkX71 chunkY71 3061 = true := by
  decide +kernel
private theorem chunkKill71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX71 chunkY71 3061 → False := by
  apply chunk_sound C [] ?_ 352 chunkX71 chunkY71 3061 chunkChecked71
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 72: 15664 search states, depth 95.
private def chunkX72 : List ℕ := [8191, 6007, 1951, 1531, 751, 607, 383, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY72 : List ℕ := [13183, 3061, 1213, 823, 487, 281, 227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked72 : chunkSearch [] 352 chunkX72 chunkY72 15607 = true := by
  decide +kernel
private theorem chunkKill72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX72 chunkY72 15607 → False := by
  apply chunk_sound C [] ?_ 352 chunkX72 chunkY72 15607 chunkChecked72
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 73: 24405 search states, depth 81.
private def chunkX73 : List ℕ := [131071, 19423, 12241, 8191, 6121, 6007, 3061, 1531, 751, 607, 383, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY73 : List ℕ := [97927, 50263, 31231, 24481, 16381, 13183, 1951, 1213, 823, 487, 281, 227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked73 : chunkSearch [] 352 chunkX73 chunkY73 155383 = true := by
  decide +kernel
private theorem chunkKill73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX73 chunkY73 155383 → False := by
  apply chunk_sound C [] ?_ 352 chunkX73 chunkY73 155383 chunkChecked73
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 74: 15364 search states, depth 87.
private def chunkX74 : List ℕ := [12241, 8191, 6121, 6007, 3061, 1531, 751, 607, 383, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY74 : List ℕ := [13183, 1951, 1213, 823, 487, 281, 227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked74 : chunkSearch [(chunkX73, chunkY73, 155383)] 352 chunkX74 chunkY74 16381 = true := by
  decide +kernel
private theorem chunkKill74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX74 chunkY74 16381 → False := by
  apply chunk_sound C [(chunkX73, chunkY73, 155383)] ?_ 352 chunkX74 chunkY74 16381 chunkChecked74
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill73 C

-- Chunk 75: 17691 search states, depth 102.
private def chunkX75 : List ℕ := [751, 607, 383, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY75 : List ℕ := [487, 281, 227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked75 : chunkSearch [(chunkX72, chunkY72, 15607), (chunkX74, chunkY74, 16381)] 352 chunkX75 chunkY75 823 = true := by
  decide +kernel
private theorem chunkKill75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX75 chunkY75 823 → False := by
  apply chunk_sound C [(chunkX72, chunkY72, 15607), (chunkX74, chunkY74, 16381)] ?_ 352 chunkX75 chunkY75 823 chunkChecked75
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill72 C
  · exact chunkKill74 C

-- Chunk 76: 21224 search states, depth 144.
private def chunkX76 : List ℕ := [383, 103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY76 : List ℕ := [487, 281, 227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked76 : chunkSearch [(chunkX75, chunkY75, 823)] 352 chunkX76 chunkY76 607 = true := by
  decide +kernel
private theorem chunkKill76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX76 chunkY76 607 → False := by
  apply chunk_sound C [(chunkX75, chunkY75, 823)] ?_ 352 chunkX76 chunkY76 607 chunkChecked76
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill75 C

-- Chunk 77: 15846 search states, depth 112.
private def chunkX77 : List ℕ := [103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY77 : List ℕ := [227, 191, 151, 127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked77 : chunkSearch [(chunkX70, chunkY70, 15583), (chunkX71, chunkY71, 3061), (chunkX76, chunkY76, 607)] 352 chunkX77 chunkY77 281 = true := by
  decide +kernel
private theorem chunkKill77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX77 chunkY77 281 → False := by
  apply chunk_sound C [(chunkX70, chunkY70, 15583), (chunkX71, chunkY71, 3061), (chunkX76, chunkY76, 607)] ?_ 352 chunkX77 chunkY77 281 chunkChecked77
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill70 C
  · exact chunkKill71 C
  · exact chunkKill76 C

-- Chunk 78: 18339 search states, depth 101.
private def chunkX78 : List ℕ := [103, 61, 47, 31, 19, 13, 7, 5]
private def chunkY78 : List ℕ := [127, 113, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked78 : chunkSearch [(chunkX69, chunkY69, 4831), (chunkX77, chunkY77, 281)] 352 chunkX78 chunkY78 151 = true := by
  decide +kernel
private theorem chunkKill78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX78 chunkY78 151 → False := by
  apply chunk_sound C [(chunkX69, chunkY69, 4831), (chunkX77, chunkY77, 281)] ?_ 352 chunkX78 chunkY78 151 chunkChecked78
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill69 C
  · exact chunkKill77 C

-- Chunk 79: 15773 search states, depth 92.
private def chunkX79 : List ℕ := [6143, 487, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY79 : List ℕ := [5843, 4831, 3623, 3301, 1811, 1663, 1523, 761, 751, 563, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked79 : chunkSearch [] 352 chunkX79 chunkY79 8191 = true := by
  decide +kernel
private theorem chunkKill79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX79 chunkY79 8191 → False := by
  apply chunk_sound C [] ?_ 352 chunkX79 chunkY79 8191 chunkChecked79
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 80: 29379 search states, depth 156.
private def chunkX80 : List ℕ := [487, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY80 : List ℕ := [3623, 3301, 1811, 1663, 1523, 761, 751, 563, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked80 : chunkSearch [(chunkX79, chunkY79, 8191)] 352 chunkX80 chunkY80 4831 = true := by
  decide +kernel
private theorem chunkKill80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX80 chunkY80 4831 → False := by
  apply chunk_sound C [(chunkX79, chunkY79, 8191)] ?_ 352 chunkX80 chunkY80 4831 chunkChecked80
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill79 C

-- Chunk 81: 17584 search states, depth 113.
private def chunkX81 : List ℕ := [563, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY81 : List ℕ := [1951, 1663, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked81 : chunkSearch [] 352 chunkX81 chunkY81 2251 = true := by
  decide +kernel
private theorem chunkKill81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX81 chunkY81 2251 → False := by
  apply chunk_sound C [] ?_ 352 chunkX81 chunkY81 2251 chunkChecked81
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 82: 15498 search states, depth 105.
private def chunkX82 : List ℕ := [9011, 8191, 4831, 1663, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY82 : List ℕ := [31231, 16381, 15493, 9661, 6143, 6007, 3623, 2927, 1951, 1811, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked82 : chunkSearch [] 352 chunkX82 chunkY82 131071 = true := by
  decide +kernel
private theorem chunkKill82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX82 chunkY82 131071 → False := by
  apply chunk_sound C [] ?_ 352 chunkX82 chunkY82 131071 chunkChecked82
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 83: 16783 search states, depth 79.
private def chunkX83 : List ℕ := [131071, 115931, 9661, 8191, 4831, 1663, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY83 : List ℕ := [262111, 190753, 91621, 79823, 48767, 31231, 16381, 15493, 9011, 6143, 6007, 3623, 2927, 1951, 1811, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked83 : chunkSearch [] 352 chunkX83 chunkY83 499711 = true := by
  decide +kernel
private theorem chunkKill83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX83 chunkY83 499711 → False := by
  apply chunk_sound C [] ?_ 352 chunkX83 chunkY83 499711 chunkChecked83
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 84: 19721 search states, depth 75.
private def chunkX84 : List ℕ := [131071, 9661, 8191, 4831, 1663, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY84 : List ℕ := [115931, 91621, 79823, 48767, 31231, 16381, 15493, 9011, 6143, 6007, 3623, 2927, 1951, 1811, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked84 : chunkSearch [] 352 chunkX84 chunkY84 190753 = true := by
  decide +kernel
private theorem chunkKill84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX84 chunkY84 190753 → False := by
  apply chunk_sound C [] ?_ 352 chunkX84 chunkY84 190753 chunkChecked84
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 85: 19149 search states, depth 116.
private def chunkX85 : List ℕ := [4831, 1663, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY85 : List ℕ := [6007, 3623, 2927, 1951, 1811, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked85 : chunkSearch [(chunkX82, chunkY82, 131071), (chunkX83, chunkY83, 499711), (chunkX84, chunkY84, 190753)] 352 chunkX85 chunkY85 6143 = true := by
  decide +kernel
private theorem chunkKill85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX85 chunkY85 6143 → False := by
  apply chunk_sound C [(chunkX82, chunkY82, 131071), (chunkX83, chunkY83, 499711), (chunkX84, chunkY84, 190753)] ?_ 352 chunkX85 chunkY85 6143 chunkChecked85
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill82 C
  · exact chunkKill83 C
  · exact chunkKill84 C

-- Chunk 86: 16157 search states, depth 116.
private def chunkX86 : List ℕ := [1663, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY86 : List ℕ := [3623, 2927, 1951, 1811, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked86 : chunkSearch [(chunkX85, chunkY85, 6143)] 352 chunkX86 chunkY86 4831 = true := by
  decide +kernel
private theorem chunkKill86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX86 chunkY86 4831 → False := by
  apply chunk_sound C [(chunkX85, chunkY85, 6143)] ?_ 352 chunkX86 chunkY86 4831 chunkChecked86
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill85 C

-- Chunk 87: 17011 search states, depth 95.
private def chunkX87 : List ℕ := [3301, 1951, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY87 : List ℕ := [4831, 3623, 1811, 1663, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked87 : chunkSearch [] 352 chunkX87 chunkY87 6007 = true := by
  decide +kernel
private theorem chunkKill87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX87 chunkY87 6007 → False := by
  apply chunk_sound C [] ?_ 352 chunkX87 chunkY87 6007 chunkChecked87
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 88: 15434 search states, depth 134.
private def chunkX88 : List ℕ := [6007, 4831, 1951, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY88 : List ℕ := [3623, 3301, 1811, 1663, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked88 : chunkSearch [] 352 chunkX88 chunkY88 6143 = true := by
  decide +kernel
private theorem chunkKill88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX88 chunkY88 6143 → False := by
  apply chunk_sound C [] ?_ 352 chunkX88 chunkY88 6143 chunkChecked88
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 89: 19528 search states, depth 116.
private def chunkX89 : List ℕ := [24571, 8191, 6143, 4831, 1951, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY89 : List ℕ := [16381, 15607, 9661, 6007, 3623, 3301, 1811, 1663, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked89 : chunkSearch [] 352 chunkX89 chunkY89 131071 = true := by
  decide +kernel
private theorem chunkKill89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX89 chunkY89 131071 → False := by
  apply chunk_sound C [] ?_ 352 chunkX89 chunkY89 131071 chunkChecked89
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 90: 15798 search states, depth 98.
private def chunkX90 : List ℕ := [4831, 3301, 751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY90 : List ℕ := [3623, 2927, 1951, 1811, 1663, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked90 : chunkSearch [] 352 chunkX90 chunkY90 6007 = true := by
  decide +kernel
private theorem chunkKill90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX90 chunkY90 6007 → False := by
  apply chunk_sound C [] ?_ 352 chunkX90 chunkY90 6007 chunkChecked90
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 91: 15330 search states, depth 82.
private def chunkX91 : List ℕ := [751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY91 : List ℕ := [1811, 1663, 1523, 761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked91 : chunkSearch [(chunkX87, chunkY87, 6007), (chunkX88, chunkY88, 6143), (chunkX89, chunkY89, 131071), (chunkX90, chunkY90, 6007)] 352 chunkX91 chunkY91 1951 = true := by
  decide +kernel
private theorem chunkKill91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX91 chunkY91 1951 → False := by
  apply chunk_sound C [(chunkX87, chunkY87, 6007), (chunkX88, chunkY88, 6143), (chunkX89, chunkY89, 131071), (chunkX90, chunkY90, 6007)] ?_ 352 chunkX91 chunkY91 1951 chunkChecked91
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill87 C
  · exact chunkKill88 C
  · exact chunkKill89 C
  · exact chunkKill90 C

-- Chunk 92: 20393 search states, depth 101.
private def chunkX92 : List ℕ := [751, 151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY92 : List ℕ := [761, 563, 487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked92 : chunkSearch [(chunkX86, chunkY86, 4831), (chunkX91, chunkY91, 1951)] 352 chunkX92 chunkY92 1523 = true := by
  decide +kernel
private theorem chunkKill92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX92 chunkY92 1523 → False := by
  apply chunk_sound C [(chunkX86, chunkY86, 4831), (chunkX91, chunkY91, 1951)] ?_ 352 chunkX92 chunkY92 1523 chunkChecked92
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill86 C
  · exact chunkKill91 C

-- Chunk 93: 18579 search states, depth 90.
private def chunkX93 : List ℕ := [151, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY93 : List ℕ := [487, 383, 311, 281, 191, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked93 : chunkSearch [(chunkX81, chunkY81, 2251), (chunkX92, chunkY92, 1523)] 352 chunkX93 chunkY93 563 = true := by
  decide +kernel
private theorem chunkKill93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX93 chunkY93 563 → False := by
  apply chunk_sound C [(chunkX81, chunkY81, 2251), (chunkX92, chunkY92, 1523)] ?_ 352 chunkX93 chunkY93 563 chunkChecked93
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill81 C
  · exact chunkKill92 C

-- Chunk 94: 20599 search states, depth 90.
private def chunkX94 : List ℕ := [524287, 388111, 131071, 19423, 8191, 1663, 751, 607, 191, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY94 : List ℕ := [776221, 499711, 262111, 190753, 155383, 91621, 31231, 16381, 15493, 6007, 1951, 1213, 487, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked94 : chunkSearch [] 352 chunkX94 chunkY94 1048447 = true := by
  decide +kernel
private theorem chunkKill94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX94 chunkY94 1048447 → False := by
  apply chunk_sound C [] ?_ 352 chunkX94 chunkY94 1048447 chunkChecked94
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 95: 16904 search states, depth 95.
private def chunkX95 : List ℕ := [524287, 131071, 19423, 8191, 1663, 751, 607, 191, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY95 : List ℕ := [499711, 388111, 262111, 190753, 155383, 91621, 31231, 16381, 15493, 6007, 1951, 1213, 487, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked95 : chunkSearch [] 352 chunkX95 chunkY95 573763 = true := by
  decide +kernel
private theorem chunkKill95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX95 chunkY95 573763 → False := by
  apply chunk_sound C [] ?_ 352 chunkX95 chunkY95 573763 chunkChecked95
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 96: 20248 search states, depth 77.
private def chunkX96 : List ℕ := [131071, 19423, 8191, 1663, 751, 607, 191, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY96 : List ℕ := [262111, 190753, 155383, 91621, 31231, 16381, 15493, 6007, 1951, 1213, 487, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked96 : chunkSearch [(chunkX94, chunkY94, 1048447), (chunkX95, chunkY95, 573763)] 352 chunkX96 chunkY96 388111 = true := by
  decide +kernel
private theorem chunkKill96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX96 chunkY96 388111 → False := by
  apply chunk_sound C [(chunkX94, chunkY94, 1048447), (chunkX95, chunkY95, 573763)] ?_ 352 chunkX96 chunkY96 388111 chunkChecked96
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill94 C
  · exact chunkKill95 C

-- Chunk 97: 17931 search states, depth 74.
private def chunkX97 : List ℕ := [19423, 8191, 1663, 751, 607, 191, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY97 : List ℕ := [131071, 91621, 31231, 16381, 15493, 6007, 1951, 1213, 487, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked97 : chunkSearch [] 352 chunkX97 chunkY97 155383 = true := by
  decide +kernel
private theorem chunkKill97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX97 chunkY97 155383 → False := by
  apply chunk_sound C [] ?_ 352 chunkX97 chunkY97 155383 chunkChecked97
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 98: 15570 search states, depth 89.
private def chunkX98 : List ℕ := [8191, 1663, 751, 607, 191, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY98 : List ℕ := [15493, 6007, 1951, 1213, 487, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked98 : chunkSearch [(chunkX96, chunkY96, 388111), (chunkX97, chunkY97, 155383)] 352 chunkX98 chunkY98 16381 = true := by
  decide +kernel
private theorem chunkKill98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX98 chunkY98 16381 → False := by
  apply chunk_sound C [(chunkX96, chunkY96, 388111), (chunkX97, chunkY97, 155383)] ?_ 352 chunkX98 chunkY98 16381 chunkChecked98
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill96 C
  · exact chunkKill97 C

-- Chunk 99: 28880 search states, depth 110.
private def chunkX99 : List ℕ := [191, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY99 : List ℕ := [151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked99 : chunkSearch [(chunkX98, chunkY98, 16381)] 352 chunkX99 chunkY99 487 = true := by
  decide +kernel
private theorem chunkKill99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX99 chunkY99 487 → False := by
  apply chunk_sound C [(chunkX98, chunkY98, 16381)] ?_ 352 chunkX99 chunkY99 487 chunkChecked99
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill98 C

-- Chunk 100: 26398 search states, depth 115.
private def chunkX100 : List ℕ := [6121, 3061, 1531, 751, 607, 487, 383, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY100 : List ℕ := [6007, 3301, 1663, 1213, 311, 281, 227, 191, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked100 : chunkSearch [] 352 chunkX100 chunkY100 8191 = true := by
  decide +kernel
private theorem chunkKill100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX100 chunkY100 8191 → False := by
  apply chunk_sound C [] ?_ 352 chunkX100 chunkY100 8191 chunkChecked100
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 101: 15737 search states, depth 95.
private def chunkX101 : List ℕ := [751, 607, 487, 383, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY101 : List ℕ := [311, 281, 227, 191, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked101 : chunkSearch [(chunkX100, chunkY100, 8191)] 352 chunkX101 chunkY101 1213 = true := by
  decide +kernel
private theorem chunkKill101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX101 chunkY101 1213 → False := by
  apply chunk_sound C [(chunkX100, chunkY100, 8191)] ?_ 352 chunkX101 chunkY101 1213 chunkChecked101
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill100 C

-- Chunk 102: 15897 search states, depth 96.
private def chunkX102 : List ℕ := [524287, 499423, 131071, 24481, 15607, 12241, 8191, 6121, 3061, 1951, 1663, 1531, 1213, 751, 607, 383, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY102 : List ℕ := [308101, 262111, 190753, 16381, 6007, 487, 311, 281, 227, 191, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked102 : chunkSearch [] 352 chunkX102 chunkY102 1048447 = true := by
  decide +kernel
private theorem chunkKill102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX102 chunkY102 1048447 → False := by
  apply chunk_sound C [] ?_ 352 chunkX102 chunkY102 1048447 chunkChecked102
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 103: 15079 search states, depth 82.
private def chunkX103 : List ℕ := [12241, 8191, 6121, 3061, 1951, 1663, 1531, 1213, 751, 607, 383, 127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY103 : List ℕ := [6007, 487, 311, 281, 227, 191, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked103 : chunkSearch [(chunkX102, chunkY102, 1048447)] 352 chunkX103 chunkY103 15607 = true := by
  decide +kernel
private theorem chunkKill103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX103 chunkY103 15607 → False := by
  apply chunk_sound C [(chunkX102, chunkY102, 1048447)] ?_ 352 chunkX103 chunkY103 15607 chunkChecked103
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill102 C

-- Chunk 104: 15796 search states, depth 124.
private def chunkX104 : List ℕ := [127, 61, 47, 31, 19, 13, 7, 5]
private def chunkY104 : List ℕ := [227, 191, 151, 113, 103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked104 : chunkSearch [(chunkX101, chunkY101, 1213), (chunkX103, chunkY103, 15607)] 352 chunkX104 chunkY104 281 = true := by
  decide +kernel
private theorem chunkKill104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX104 chunkY104 281 → False := by
  apply chunk_sound C [(chunkX101, chunkY101, 1213), (chunkX103, chunkY103, 15607)] ?_ 352 chunkX104 chunkY104 281 chunkChecked104
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill101 C
  · exact chunkKill103 C

-- Chunk 105: 16622 search states, depth 102.
private def chunkX105 : List ℕ := [61, 47, 31, 19, 13, 7, 5]
private def chunkY105 : List ℕ := [103, 37, 17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked105 : chunkSearch [(chunkX80, chunkY80, 4831), (chunkX93, chunkY93, 563), (chunkX99, chunkY99, 487), (chunkX104, chunkY104, 281)] 352 chunkX105 chunkY105 113 = true := by
  decide +kernel
private theorem chunkKill105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX105 chunkY105 113 → False := by
  apply chunk_sound C [(chunkX80, chunkY80, 4831), (chunkX93, chunkY93, 563), (chunkX99, chunkY99, 487), (chunkX104, chunkY104, 281)] ?_ 352 chunkX105 chunkY105 113 chunkChecked105
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill80 C
  · exact chunkKill93 C
  · exact chunkKill99 C
  · exact chunkKill104 C

-- Chunk 106: 15382 search states, depth 101.
private def chunkX106 : List ℕ := [19, 13, 7, 5]
private def chunkY106 : List ℕ := [17, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked106 : chunkSearch [(chunkX3, chunkY3, 991), (chunkX30, chunkY30, 103), (chunkX67, chunkY67, 73), (chunkX78, chunkY78, 151), (chunkX105, chunkY105, 113)] 352 chunkX106 chunkY106 31 = true := by
  decide +kernel
private theorem chunkKill106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX106 chunkY106 31 → False := by
  apply chunk_sound C [(chunkX3, chunkY3, 991), (chunkX30, chunkY30, 103), (chunkX67, chunkY67, 73), (chunkX78, chunkY78, 151), (chunkX105, chunkY105, 113)] ?_ 352 chunkX106 chunkY106 31 chunkChecked106
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill3 C
  · exact chunkKill30 C
  · exact chunkKill67 C
  · exact chunkKill78 C
  · exact chunkKill105 C

-- Chunk 107: 21012 search states, depth 100.
private def chunkX107 : List ℕ := [127, 73, 61, 37, 31, 19, 17, 7, 5]
private def chunkY107 : List ℕ := [67, 13, 3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked107 : chunkSearch [] 352 chunkX107 chunkY107 223 = true := by
  decide +kernel
private theorem chunkKill107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX107 chunkY107 223 → False := by
  apply chunk_sound C [] ?_ 352 chunkX107 chunkY107 223 chunkChecked107
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 108: 14269 search states, depth 113.
private def chunkX108 : List ℕ := []
private def chunkY108 : List ℕ := [3, 11, 23, 43, 137, 257, 547]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked108 : chunkSearch [(chunkX0, chunkY0, 127), (chunkX1, chunkY1, 67), (chunkX106, chunkY106, 31), (chunkX107, chunkY107, 223)] 352 chunkX108 chunkY108 3 = true := by
  decide +kernel
private theorem chunkKill108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX108 chunkY108 3 → False := by
  apply chunk_sound C [(chunkX0, chunkY0, 127), (chunkX1, chunkY1, 67), (chunkX106, chunkY106, 31), (chunkX107, chunkY107, 223)] ?_ 352 chunkX108 chunkY108 3 chunkChecked108
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill0 C
  · exact chunkKill1 C
  · exact chunkKill106 C
  · exact chunkKill107 C
/-- Complete finite search with no remaining arithmetic branch. -/
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 11, 23, 43, 137, 257, 547] : List ℕ), y ∉ P) : False := by
  apply chunkKill108 C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Sole3SevenEightCertificate

/-!
Cancellation and virtual-kernel normalization for the three low-even branches
with sole repeated odd prime 3 of exponent seven. Append after the three
independently checked finite-search certificates. No local Lean was installed.
-/

namespace Erdos1052ThreeSevenLowEvenCancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

theorem residual_normalize {a k r b : ℕ} {Q : Finset ℕ}
    (hr : 0 < r) (hseed : r ∣ 2 ^ a + 1) (ha : k ≤ a)
    (E : (2 ^ a + 1) * 2 ^ k * ∏ q ∈ Q, (q + 1) =
      2 ^ a * (r * 3 ^ b) * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 3 ^ b) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, ?_⟩
  rw [ht, had, pow_add] at E
  apply Nat.eq_of_mul_eq_mul_left (show 0 < r * 2 ^ k by positivity)
  calc
    (r * 2 ^ k) * (t * ∏ q ∈ Q, (q + 1)) =
        (r * t) * 2 ^ k * ∏ q ∈ Q, (q + 1) := by ring
    _ = (2 ^ k * 2 ^ d) * (r * 3 ^ b) * ∏ q ∈ Q, q := E
    _ = (r * 2 ^ k) * ((2 ^ d * 3 ^ b) * ∏ q ∈ Q, q) := by ring

theorem residual_facts {a k r b : ℕ} {Q : Finset ℕ}
    (hr : 0 < r) (hseed : r ∣ 2 ^ a + 1) (ha : k ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 2 ^ k * ∏ q ∈ Q, (q + 1) =
      2 ^ a * (r * 3 ^ b) * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ (b + 1) ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, Et⟩ := residual_normalize hr hseed ha E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 3 ^ b → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | hthree
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow hthree)
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 3 ^ b) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact S6 c hc hc2 (by simp [hc2, hc3]) p hp
  · intro hd
    have hh : 3 ^ (b + 1) ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et, pow_succ] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ b * 3 ∣ 3 ^ b * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ b)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

theorem base_forced {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) :
    ({23, 137, 547} : Finset ℕ) ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 7) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have h547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (by simp) 547 h547 (by norm_num)
  have h23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (by simp) 137 h137 (by norm_num)
  simp [Finset.insert_subset_iff, h23, h137, h547]

theorem exclude_two {a : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) : False := by
  have hbase := base_forced hP E
  have h23 : 23 ∈ P := hbase (by simp)
  have h137 : 137 ∈ P := hbase (by simp)
  have h547 : 547 ∈ P := hbase (by simp)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 7) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 5 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) hseed
  have hW : ({5, 23, 137, 547} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h5, h23, h137, h547]
  let Q := P \ ({5, 23, 137, 547} : Finset ℕ)
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have Estripped := E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at Estripped
  have hnum : (∏ p ∈ ({5, 23, 137, 547} : Finset ℕ), (p + 1)) = 10889856 := by decide
  have hden : (∏ p ∈ ({5, 23, 137, 547} : Finset ℕ), p) = 8617985 := by decide
  rw [hnum, hden, pow_succ] at Estripped
  have EQ : (2 ^ a + 1) * 256 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 405 * ∏ q ∈ Q, q := by
    dsimp only [Q]
    nlinarith only [Estripped]
  obtain ⟨s1, s3, s6, led⟩ := residual_facts (k := 8) (r := 5) (b := 4)
    (by norm_num) hseed (by omega) hQ h3Q EQ
  have Ecert : (2 ^ a + 1) * 512 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 405 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Sole3SevenTwoCertificate.Ctx Q a :=
    { hP := hQ, E := Ecert, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  have hExcluded : ∀ y ∈ ([3, 5, 23, 137, 547] : List ℕ), y ∉ Q := by
    intro y hy hmem
    obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact h3 hyP
    all_goals exact hyW (by simp)
  exact Erdos1052Sole3SevenTwoCertificate.forest_contradiction C hExcluded

theorem exclude_four {a : ℕ} {P : Finset ℕ}
    (ha : a % 8 = 4) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) : False := by
  have hbase := base_forced hP E
  have h23 : 23 ∈ P := hbase (by simp)
  have h137 : 137 ∈ P := hbase (by simp)
  have h547 : 547 ∈ P := hbase (by simp)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 7) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 17 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 4) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (by simp) hseed
  have hW : ({17, 23, 137, 547} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h17, h23, h137, h547]
  let Q := P \ ({17, 23, 137, 547} : Finset ℕ)
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have Estripped := E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at Estripped
  have hnum : (∏ p ∈ ({17, 23, 137, 547} : Finset ℕ), (p + 1)) = 32669568 := by decide
  have hden : (∏ p ∈ ({17, 23, 137, 547} : Finset ℕ), p) = 29301149 := by decide
  rw [hnum, hden, pow_succ] at Estripped
  have EQ : (2 ^ a + 1) * 256 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 459 * ∏ q ∈ Q, q := by
    dsimp only [Q]
    nlinarith only [Estripped]
  obtain ⟨s1, s3, s6, led⟩ := residual_facts (k := 8) (r := 17) (b := 3)
    (by norm_num) hseed (by omega) hQ h3Q EQ
  have Ecert : (2 ^ a + 1) * 512 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 459 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Sole3SevenFourCertificate.Ctx Q a :=
    { hP := hQ, E := Ecert, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  have hExcluded : ∀ y ∈ ([3, 17, 23, 137, 547] : List ℕ), y ∉ Q := by
    intro y hy hmem
    obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact h3 hyP
    all_goals exact hyW (by simp)
  exact Erdos1052Sole3SevenFourCertificate.forest_contradiction C hExcluded

theorem exclude_eight {a : ℕ} {P : Finset ℕ}
    (ha : a % 16 = 8) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) : False := by
  have hbase := base_forced hP E
  have h23 : 23 ∈ P := hbase (by simp)
  have h137 : 137 ∈ P := hbase (by simp)
  have h547 : 547 ∈ P := hbase (by simp)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 7) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 257 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (by simp) hseed
  have h43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (by simp) 257 h257 (by norm_num)
  have h11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (by simp) 43 h43 (by norm_num)
  have hW : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h11, h23, h43, h137, h257, h547]
  let Q := P \ ({11, 23, 43, 137, 257, 547} : Finset ℕ)
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have Estripped := E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at Estripped
  have hnum : (∏ p ∈ ({11, 23, 43, 137, 257, 547} : Finset ℕ), (p + 1)) = 247243290624 := by decide
  have hden : (∏ p ∈ ({11, 23, 43, 137, 257, 547} : Finset ℕ), p) = 209522174917 := by decide
  rw [hnum, hden, pow_succ] at Estripped
  have EQ : (2 ^ a + 1) * 4096 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 6939 * ∏ q ∈ Q, q := by
    dsimp only [Q]
    nlinarith only [Estripped]
  obtain ⟨s1, s3, s6, led⟩ := residual_facts (k := 12) (r := 257) (b := 3)
    (by norm_num) hseed (by omega) hQ h3Q EQ
  have Ecert : (2 ^ a + 1) * 8192 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 6939 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Sole3SevenEightCertificate.Ctx Q a :=
    { hP := hQ, E := Ecert, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  have hExcluded : ∀ y ∈ ([3, 11, 23, 43, 137, 257, 547] : List ℕ), y ∉ Q := by
    intro y hy hmem
    obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3 hyP
    all_goals exact hyW (by simp)
  exact Erdos1052Sole3SevenEightCertificate.forest_contradiction C hExcluded

theorem excluded_low_even {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 0) (h16 : a % 16 ≠ 0) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) : False := by
  have hcases : a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 := by omega
  rcases hcases with ht | hf | he
  · exact exclude_two ht hm hP h3 E
  · exact exclude_four hf hm hP h3 E
  · exact exclude_eight he hm hP h3 E


end Erdos1052ThreeSevenLowEvenCancellation

/-
Canonical import:
OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
Exact target:
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, fun n h hS he hm ha h16 _ _ => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnlarge : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  norm_num only [show (3 : ℕ) ^ 7 = 2187 by norm_num,
    show 1 + (2187 : ℕ) = 2188 by norm_num] at E
  have h3not : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    simp
  exact (Erdos1052ThreeSevenLowEvenCancellation.excluded_low_even ha h16
    (by omega : 128 ≤ padicValNat 2 n) hP h3not E).elim
