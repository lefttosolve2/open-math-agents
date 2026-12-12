import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @alanaut24

/-!
Complete proof of the registered sole repeated odd prime power 3^5 branch.
Odd binary exponents and all three low-even classes are excluded by exact finite
forest certificates after cancellation of forced primes. The existing dyadic
hypotheses then force 2^20 to divide the binary exponent; @ryansolves' high branch
proof from PR #43638 excludes this remaining case. The registered conclusion
holds with bound zero (its assumptions already include a >= 262).

The finite-search checker adapts @gregplumbly's PR #41247, @aroth01's checker,
and @adammcarter's merged source/path/tail lemmas. @aroth01's merged PR #38177
previously observed termination of the complete odd search. Independently
replayed exact-integer searches verify 278687, 913, 18157 and 23404 states.
The high component is credited to @ryansolves, commit
c1a6d575005caa22d6c86daa9c16ca85a91dd80d. Its 1064 original state lists were
compressed by sharing exact suffixes, and all lists were re-expanded and audited.
Its numerical factor hints now use 521 prime-modulus buckets, with every original
chunk replayed and every queried Boolean decision preserved. All mathematical
proof steps of that component are retained. The dyadic-lifting lemma
is copied from @adammcarter's accepted child reduction to avoid descendant imports.
The odd certificate uses 23 separately checked chunks and bounded sublist products.
All composite exclusions use explicit proper-divisor checks in Lean. No local
Lean/Mathlib installation was used; GitHub kernel checking remains required.
-/

namespace Erdos1052Sole3FiveOddCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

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

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def witnessProduct : ℕ := 833450702861953100739507138825147189945977520027029883932601316955484487622935519777002198987294400159355637082599129309768323023359208331191022971315287575026611249584784748612203820184159224881411482828504535769218565426923871219612323416626640299936238308357971712406893198559533100534453809036597279609649811586362950405873160702776005283719476414706879579933569308062764952855682972631975070083807021245693378048493884700345362123084533135468183001278048360548317078927795339772962068922833779183735513373145430926028113702996844622194189355731020742924554232704488647063913937194639239904481892505271956283651615841620633529747072189830636578254153806535819009783986316895498627125163081158986872332060195142572452888410737351704638932689727882902409797890388804377961129114320771498519243607946627616978144059694712278378709914997923536587260342973301891530726718099151651594743785893906652420847513925545419379333860066717353341627446479904771875873277508946681015995511267240984209403870496971906848299185534930524187000904377307746006187848686251343996431051497693633370443055055724787173198947177798256307919332802276123260889390747686230642750595640024918695888374012458365109045747041518580080721627753646383508356873491048843135030714457857836810936280747506081797371373654124808523052771272767083711623194815614430798425820393260027273878914456067352300142757608812026206215710837737360785260764675826318173450828100494125754695538688939175525271057286377529465609858583826308774316381009766631738484045743270998481310089111997044513808734744680438282335431905718159595065523814990541491882178277609197067176449260544023741332718042681603784047929191833172076621563487885354871358323048786757542928836512410283418328984267652254270088588527051891301070162604388693055908228468298328664312641105048435508031248152008208153218159249394321562960896953089657222766604930939053531012389621143238383064494023215322106804254976355476453020463109661458622909243615280318125046841271017477238973099792537696811017077784070760985585754939287764699948901627230193765115174207030592195084391270398735034811585865964536015596072972801132858601790772260444546294886670318415138863265797947921324011734996418381342168580146691558947901163942997881073506120704766566820781432504002518387658566732235855676880642461245710307939338312864039071550885427364151908567185863961664748750565930099971658097243160451535107302787330720332537750154140008481155045476726840012029270780459286053710944271159471522818550444982016428189573197353329904495721673934473410663715212523344979889594292936343323822568308696083521152262263318309242372526956088692207999790998143203973124660931243987554411817686124193159488235492770887808621343689164810011776059072016484282484388257751797286865094525096128287310591128243972999718518641429601782807304634448926395756434333241391138607417868681175649162091446742974557246127773060851845523496062433282146191217463858930326663171537425507995673830919123718187592729547482679934601986230062714933484609641335627330198096526126952103531241487631456247814698553356438636593829329145560599360438725812005333355261230994046128774685357588555949119011826527591271149750445093607013668288800731313585269675391758724107107625005007238002141819281495829998170015

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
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
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg] using hlarge
    exact any_factor_sound hF

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 5).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

def upOk (X : List ℕ) : Bool := decide (2 * 243 * X.prod ≤ 256 * succProd X)

def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 5 == 0 then 3 else 4

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 256 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 256 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 256 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 128 + 1) * 256 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 256 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 47, 61, 71, 79, 97, 73, 83, 67, 113, 131, 107, 103, 167, 151, 109, 89, 101, 173, 157, 127, 181, 149, 163, 229, 211, 233, 139, 223, 269, 283, 313, 179, 317, 191, 197, 227, 241, 257, 277, 281, 373, 137, 199, 239, 311, 251, 331, 379, 677, 349, 367, 401, 409, 449, 457, 647, 193, 271, 293, 347, 383, 487, 653, 839, 263, 337, 353, 389, 431, 541, 557, 821, 887, 1681, 307, 419, 491, 509, 563, 569, 619, 631, 643, 661, 673, 709, 761, 829, 941, 983, 3529, 421, 439, 443, 461, 479, 577, 641, 683, 743, 1187, 1289, 1307, 2153, 3571, 359, 463, 467, 503, 523, 593, 617, 659, 719, 751, 769, 853, 859, 877, 937, 991, 1013, 1123, 1171, 1367, 1531, 1571, 1607, 1733, 1877, 2551, 2683, 397, 433, 521, 547, 571, 599, 607, 733, 739, 787, 811, 967, 1033, 1063, 1091, 1103, 1109, 1129, 1153, 1201, 1213, 1237, 1277, 1283, 1319, 1321, 1447, 1451, 1493, 1499, 1511, 1543, 1567, 1699, 1789, 1811, 1823, 1867, 1889, 2099, 2113, 2473, 2531, 2543, 2633, 2887, 3149, 3391, 4603, 7247, 8321, 499, 613, 773, 797, 809, 827, 857, 863, 883, 919, 947, 953, 971, 977, 997, 1019, 1021, 1039, 1097, 1181, 1217, 1223, 1259, 1279, 1291, 1297, 1301, 1381, 1423, 1487, 1609, 1621, 1663, 1693, 1721, 1747, 1759, 1777, 1783, 1847, 1873, 1973, 2027, 2069, 2111, 2129, 2243, 2341, 2351, 2383, 2389, 2503, 2663, 2707, 2749, 2803, 2879, 2953, 3011, 3067, 3089, 3109, 3137, 3259, 3301, 3313, 3389, 3569, 3623, 3847, 3931, 4241, 4253, 4307, 4423, 4507, 4591, 4723, 4889, 4987, 4999, 5059, 5527, 5671, 5693, 5923, 6101, 6113, 6247, 6803, 7129, 7349, 7681, 7817, 7949, 8641, 9007, 9173, 9377, 10357, 10909, 11183, 12433, 17291, 20333, 29959, 37831, 587, 601, 691, 701, 757, 881, 929, 1009, 1031, 1049, 1051, 1061, 1087, 1093, 1151, 1163, 1229, 1249, 1303, 1361, 1373, 1399, 1429, 1433, 1439, 1453, 1459, 1483, 1523, 1553, 1559, 1583, 1601, 1619, 1627, 1657, 1667, 1669, 1697, 1709, 1723, 1741, 1753, 1801, 1901, 1913, 1931, 1951, 1987, 1999, 2011, 2017, 2029, 2039, 2053, 2081, 2087, 2131, 2137, 2161, 2207, 2213, 2237, 2239, 2251, 2267, 2269, 2281, 2287, 2339, 2347, 2357, 2399, 2417, 2437, 2441, 2477, 2521, 2539, 2579, 2609, 2617, 2647, 2671, 2699, 2711, 2729, 2767, 2791, 2801, 2819, 2833, 2837, 2843, 2851, 2927, 2963, 2969, 2971, 3019, 3023, 3037, 3041, 3079, 3119, 3163, 3167, 3217, 3229, 3299, 3343, 3361, 3413, 3449, 3461, 3511, 3517, 3539, 3547, 3557, 3581, 3583, 3643, 3673, 3701, 3727, 3739, 3769, 3821, 3851, 3869, 3877, 3889, 3911, 3923, 3929, 3947, 4021, 4091, 4099, 4217, 4259, 4261, 4289, 4297, 4327, 4421, 4451, 4561, 4651, 4673, 4679, 4871, 4877, 4903, 4937, 4951, 4973, 4993, 5051, 5087, 5119, 5167, 5171, 5179, 5197, 5233, 5237, 5279, 5309, 5333, 5399, 5591, 5623, 5647, 5669, 5701, 5749, 5813, 5827, 5879, 5903, 5939, 5969, 6011, 6089, 6091, 6121, 6133, 6151, 6199, 6203, 6217, 6229, 6361, 6421, 6427, 6521, 6529, 6571, 6581, 6607, 6653, 6691, 6761, 6827, 6829, 6961, 6971, 7027, 7057, 7069, 7121, 7151, 7193, 7213, 7237, 7253, 7331, 7333, 7477, 7481, 7547, 7669, 7741, 7811, 7829, 7873, 7879, 8069, 8123, 8219, 8233, 8237, 8273, 8297, 8627, 8629, 8677, 8741, 8807, 8819, 8821, 8923, 8941, 9001, 9167, 9241, 9263, 9277, 9283, 9293, 9349, 9397, 9437, 9461, 9551, 9679, 9857, 9949, 9967, 10009, 10079, 10133, 10159, 10223, 10333, 10501, 10513, 10667, 10837, 10867, 10979, 11003, 11071, 11251, 11351, 11393, 11471, 11593, 11621, 11813, 11887, 11927, 11987, 12037, 12449, 12473, 12539, 12583, 12619, 12659, 12671, 12809, 12853, 12899, 12907, 12917, 12959, 12997, 13207, 13291, 13331, 13367, 13469, 13613, 13667, 13721, 13789, 13841, 13921, 13963, 13997, 14071, 14387, 14411, 14447, 14533, 14633, 14713, 14891, 15131, 15173, 15299, 15349, 15451, 15497, 15541, 15581, 15601, 15731, 16069, 16139, 16223, 16381, 16453, 16477, 16561, 16693, 16763, 17231, 17609, 17729, 17957, 18041, 18223, 18379, 18427, 18517, 18583, 18719, 18947, 19301, 19427, 19501, 19571, 19717, 20323, 20357, 20549, 20897, 21061, 21157, 21193, 21227, 21323, 21407, 21821, 21841, 22577, 22613, 22699, 22739, 23081, 23767, 24109, 24169, 24229, 24821, 25097, 25469, 26177, 26189, 26489, 26627, 26683, 26849, 26879, 27103, 27239, 27617, 27793, 27917, 27953, 28031, 28547, 28591, 28627, 28961, 29851, 30431, 30931, 31013, 31387, 31883, 32141, 32203, 32233, 32423, 33601, 33721, 33773, 34231, 35023, 35363, 35747, 35797, 36709, 36877, 36979, 37139, 37699, 38047, 38279, 38327, 38377, 38543, 38651, 39779, 40093, 40357, 40801, 40993, 41357, 42293, 42461, 42509, 43013, 43133, 44843, 44917, 46811, 47857, 48299, 48341, 49823, 51349, 52727, 53173, 53197, 54181, 55163, 55813, 55949, 56671, 58099, 58189, 58271, 59671, 60337, 60737, 63421, 64279, 64499, 65437, 66089, 66697, 67189, 67559, 70667, 70901, 71261, 71719, 72053, 72221, 72953, 73061, 73523, 75917, 76387, 77617, 77863, 78157, 78437, 80513, 80909, 80953, 82699, 83857, 84463, 88747, 89273, 89519, 89527, 90703, 93103, 93179, 93893, 94613, 95189, 96289, 97613, 97973, 99089, 100769, 100999, 102533, 102539, 109097, 109819, 110023, 111871, 113089, 117353, 118163, 119653, 122131, 127597, 128291, 135617, 148303, 153269, 159779, 162709, 173431, 182239, 192601, 194101, 194309, 195479, 198571, 208213, 210437, 211663, 213589, 220673, 224131, 225263, 245527, 255847, 264553, 273181, 292661, 304961, 317771, 348731, 370571, 372943, 378823, 390211, 401839, 406037, 468371, 472541, 513053, 580529, 597187, 704303, 723263, 727241, 923453, 958289, 1074299, 1076297, 1306667, 1457891, 2198003, 2209853, 2372141, 3518413, 32475979, 50817757]

def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 5).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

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

private def chunkX0 : List ℕ := [73, 37, 19, 17, 13, 11, 7, 5]
private def chunkY0 : List ℕ := [67, 43, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked0 : chunkSearch [] 224 chunkX0 chunkY0 103 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 103 → False := by
  apply chunk_sound C [] ?_ 224 chunkX0 chunkY0 103 chunkChecked0
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX1 : List ℕ := [3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY1 : List ℕ := [1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked1 : chunkSearch [] 224 chunkX1 chunkY1 5503 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 5503 → False := by
  apply chunk_sound C [] ?_ 224 chunkX1 chunkY1 5503 chunkChecked1
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX2 : List ℕ := [383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY2 : List ℕ := [311, 257, 191, 137, 127, 103, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked2 : chunkSearch [(chunkX1, chunkY1, 5503)] 224 chunkX2 chunkY2 733 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 733 → False := by
  apply chunk_sound C [(chunkX1, chunkY1, 5503)] ?_ 224 chunkX2 chunkY2 733 chunkChecked2
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill1 C

private def chunkX3 : List ℕ := [210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY3 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked3 : chunkSearch [] 224 chunkX3 chunkY3 262111 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 262111 → False := by
  apply chunk_sound C [] ?_ 224 chunkX3 chunkY3 262111 chunkChecked3
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX4 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY4 : List ℕ := [210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked4 : chunkSearch [] 224 chunkX4 chunkY4 372871 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 372871 → False := by
  apply chunk_sound C [] ?_ 224 chunkX4 chunkY4 372871 chunkChecked4
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX5 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY5 : List ℕ := [156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked5 : chunkSearch [(chunkX3, chunkY3, 262111), (chunkX4, chunkY4, 372871)] 224 chunkX5 chunkY5 162947 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 162947 → False := by
  apply chunk_sound C [(chunkX3, chunkY3, 262111), (chunkX4, chunkY4, 372871)] ?_ 224 chunkX5 chunkY5 162947 chunkChecked5
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill3 C
  · exact chunkKill4 C

private def chunkX6 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY6 : List ℕ := [108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked6 : chunkSearch [(chunkX5, chunkY5, 162947)] 224 chunkX6 chunkY6 121951 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 121951 → False := by
  apply chunk_sound C [(chunkX5, chunkY5, 162947)] ?_ 224 chunkX6 chunkY6 121951 chunkChecked6
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill5 C

private def chunkX7 : List ℕ := [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY7 : List ℕ := [7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked7 : chunkSearch [(chunkX6, chunkY6, 121951)] 224 chunkX7 chunkY7 7621 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 7621 → False := by
  apply chunk_sound C [(chunkX6, chunkY6, 121951)] ?_ 224 chunkX7 chunkY7 7621 chunkChecked7
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill6 C

private def chunkX8 : List ℕ := [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY8 : List ℕ := [26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked8 : chunkSearch [] 224 chunkX8 chunkY8 37591 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 37591 → False := by
  apply chunk_sound C [] ?_ 224 chunkX8 chunkY8 37591 chunkChecked8
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX9 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY9 : List ℕ := [11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked9 : chunkSearch [] 224 chunkX9 chunkY9 13183 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 13183 → False := by
  apply chunk_sound C [] ?_ 224 chunkX9 chunkY9 13183 chunkChecked9
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX10 : List ℕ := [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY10 : List ℕ := [9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked10 : chunkSearch [] 224 chunkX10 chunkY10 13183 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 13183 → False := by
  apply chunk_sound C [] ?_ 224 chunkX10 chunkY10 13183 chunkChecked10
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX11 : List ℕ := [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY11 : List ℕ := [8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked11 : chunkSearch [(chunkX9, chunkY9, 13183), (chunkX10, chunkY10, 13183)] 224 chunkX11 chunkY11 9397 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 9397 → False := by
  apply chunk_sound C [(chunkX9, chunkY9, 13183), (chunkX10, chunkY10, 13183)] ?_ 224 chunkX11 chunkY11 9397 chunkChecked11
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill9 C
  · exact chunkKill10 C

private def chunkX12 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY12 : List ℕ := [7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked12 : chunkSearch [(chunkX11, chunkY11, 9397)] 224 chunkX12 chunkY12 7621 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 7621 → False := by
  apply chunk_sound C [(chunkX11, chunkY11, 9397)] ?_ 224 chunkX12 chunkY12 7621 chunkChecked12
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill11 C

private def chunkX13 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY13 : List ℕ := [4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked13 : chunkSearch [(chunkX7, chunkY7, 7621), (chunkX8, chunkY8, 37591), (chunkX12, chunkY12, 7621)] 224 chunkX13 chunkY13 4943 = true := by
  decide +kernel
private theorem chunkKill13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX13 chunkY13 4943 → False := by
  apply chunk_sound C [(chunkX7, chunkY7, 7621), (chunkX8, chunkY8, 37591), (chunkX12, chunkY12, 7621)] ?_ 224 chunkX13 chunkY13 4943 chunkChecked13
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill7 C
  · exact chunkKill8 C
  · exact chunkKill12 C

private def chunkX14 : List ℕ := [8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY14 : List ℕ := [9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked14 : chunkSearch [] 224 chunkX14 chunkY14 13183 = true := by
  decide +kernel
private theorem chunkKill14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX14 chunkY14 13183 → False := by
  apply chunk_sound C [] ?_ 224 chunkX14 chunkY14 13183 chunkChecked14
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX15 : List ℕ := [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY15 : List ℕ := [3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked15 : chunkSearch [(chunkX14, chunkY14, 13183)] 224 chunkX15 chunkY15 5503 = true := by
  decide +kernel
private theorem chunkKill15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX15 chunkY15 5503 → False := by
  apply chunk_sound C [(chunkX14, chunkY14, 13183)] ?_ 224 chunkX15 chunkY15 5503 chunkChecked15
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill14 C

private def chunkX16 : List ℕ := [127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def chunkY16 : List ℕ := [443, 383, 367, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked16 : chunkSearch [] 224 chunkX16 chunkY16 617 = true := by
  decide +kernel
private theorem chunkKill16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX16 chunkY16 617 → False := by
  apply chunk_sound C [] ?_ 224 chunkX16 chunkY16 617 chunkChecked16
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX17 : List ℕ := [127, 73, 47, 37, 23, 19, 13, 11, 7, 5]
private def chunkY17 : List ℕ := [1033, 751, 571, 367, 103, 43, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked17 : chunkSearch [] 224 chunkX17 chunkY17 1471 = true := by
  decide +kernel
private theorem chunkKill17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX17 chunkY17 1471 → False := by
  apply chunk_sound C [] ?_ 224 chunkX17 chunkY17 1471 chunkChecked17
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX18 : List ℕ := [37, 23, 19, 13, 11, 7, 5]
private def chunkY18 : List ℕ := [43, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked18 : chunkSearch [(chunkX17, chunkY17, 1471)] 224 chunkX18 chunkY18 47 = true := by
  decide +kernel
private theorem chunkKill18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX18 chunkY18 47 → False := by
  apply chunk_sound C [(chunkX17, chunkY17, 1471)] ?_ 224 chunkX18 chunkY18 47 chunkChecked18
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill17 C

private def chunkX19 : List ℕ := [151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]
private def chunkY19 : List ℕ := [367, 37, 17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked19 : chunkSearch [] 224 chunkX19 chunkY19 751 = true := by
  decide +kernel
private theorem chunkKill19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX19 chunkY19 751 → False := by
  apply chunk_sound C [] ?_ 224 chunkX19 chunkY19 751 chunkChecked19
  exact fun _ _ _ h => (List.not_mem_nil h).elim

private def chunkX20 : List ℕ := [23, 19, 13, 11, 7, 5]
private def chunkY20 : List ℕ := [17, 3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked20 : chunkSearch [(chunkX2, chunkY2, 733), (chunkX13, chunkY13, 4943), (chunkX15, chunkY15, 5503), (chunkX16, chunkY16, 617), (chunkX18, chunkY18, 47), (chunkX19, chunkY19, 751)] 224 chunkX20 chunkY20 37 = true := by
  decide +kernel
private theorem chunkKill20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX20 chunkY20 37 → False := by
  apply chunk_sound C [(chunkX2, chunkY2, 733), (chunkX13, chunkY13, 4943), (chunkX15, chunkY15, 5503), (chunkX16, chunkY16, 617), (chunkX18, chunkY18, 47), (chunkX19, chunkY19, 751)] ?_ 224 chunkX20 chunkY20 37 chunkChecked20
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill2 C
  · exact chunkKill13 C
  · exact chunkKill15 C
  · exact chunkKill16 C
  · exact chunkKill18 C
  · exact chunkKill19 C

private def chunkX21 : List ℕ := [13, 11, 7, 5]
private def chunkY21 : List ℕ := [3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked21 : chunkSearch [(chunkX0, chunkY0, 103), (chunkX20, chunkY20, 37)] 224 chunkX21 chunkY21 17 = true := by
  decide +kernel
private theorem chunkKill21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX21 chunkY21 17 → False := by
  apply chunk_sound C [(chunkX0, chunkY0, 103), (chunkX20, chunkY20, 37)] ?_ 224 chunkX21 chunkY21 17 chunkChecked21
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill0 C
  · exact chunkKill20 C

private def chunkX22 : List ℕ := []
private def chunkY22 : List ℕ := [3, 31, 61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked22 : chunkSearch [(chunkX21, chunkY21, 17)] 224 chunkX22 chunkY22 3 = true := by
  decide +kernel
private theorem chunkKill22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX22 chunkY22 3 → False := by
  apply chunk_sound C [(chunkX21, chunkY21, 17)] ?_ 224 chunkX22 chunkY22 3 chunkChecked22
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill21 C

theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 31, 61] : List ℕ), y ∉ P) : False := by
  apply chunkKill22 C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Sole3FiveOddCertificate

namespace Erdos1052Sole3FiveTwoCertificate

open Erdos1052Sole3FiveOddCertificate
  (subProds opens succProd St incl excl mem_subProds dvd_of_primes mem_opens succProd_eq prod_eq prod_mul_dvd pow_window weight_list)

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

def witnessProduct : ℕ := 8580495

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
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
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg] using hlarge
    exact any_factor_sound hF

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

def upOk (X : List ℕ) : Bool := decide (2 * 405 * X.prod ≤ 512 * succProd X)

def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 5 == 0 then 3 else 4

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 512 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 405 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 512 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 405 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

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
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 23, 17, 19]

def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProds (opens X)).foldl (fun b d =>
    (List.range 5).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

def search : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && search fuel X Y N'
        else decide (N ∉ X) && search fuel (N :: X) Y N && search fuel X (N :: Y) N

theorem search_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      search fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [search] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hh : winOk X Y factors N (advance X Y N) = true ∧
            search fuel X Y (advance X Y N) = true := by
          simpa only [search, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact search_sound C fuel X Y (advance X Y N) hh.2 (extend C hs hh.1)
      · have hh : (N ∉ X ∧ search fuel (N :: X) Y N = true) ∧
            search fuel X (N :: Y) N = true := by
          simpa only [search, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact search_sound C fuel (N :: X) Y N hh.1.2 (incl hs hy hh.1.1)
        · exact search_sound C fuel X (N :: Y) N hh.2 (excl hs hy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem search_checked : search 48 [] [3, 5, 31, 61] 3 = true := by decide +kernel

theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 5, 31, 61] : List ℕ), y ∉ P) : False := by
  apply search_sound C 48 [] [3, 5, 31, 61] 3 search_checked
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Sole3FiveTwoCertificate

namespace Erdos1052Sole3FiveFourCertificate

open Erdos1052Sole3FiveOddCertificate
  (subProds opens succProd St incl excl mem_subProds dvd_of_primes mem_opens succProd_eq prod_eq prod_mul_dvd pow_window weight_list)

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

def witnessProduct : ℕ := 467030833452927534265876864579019353810844944892016512199388266789788094462456946287201293370857252656964969425737750934856220975957070919383284208605381055602959026306077190993462228530048417655189760013040104635116149258767569662852128849119571021947408115315708270960218985814095843237880474850714981757420216638370972194025908367141629042875916011136760815494481074760457682047707452574603154405121037572416724479000328893665348144553630986731545770394604763830405063529956002171926323550845716650837344273742798442106726588160395656532912500080965

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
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
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg] using hlarge
    exact any_factor_sound hF

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

def upOk (X : List ℕ) : Bool := decide (2 * 459 * X.prod ≤ 512 * succProd X)

def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 4 == 0 then 2 else 3

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 512 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 459 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 512 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 459 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 4 ∣ 3 ^ a * s) : 3 ^ 4 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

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
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 17, 19, 13, 23, 31, 29, 43, 37, 41, 59, 53, 47, 71, 113, 73, 79, 83, 61, 89, 67, 101, 137, 103, 109, 131, 149, 157, 97, 151, 211, 1447, 107, 127, 139, 163, 167, 173, 179, 199, 233, 293, 317, 353, 743, 761, 887, 1129, 1171, 1681, 229, 239, 241, 251, 257, 281, 331, 367, 397, 431, 457, 487, 523, 541, 563, 571, 607, 647, 661, 709, 821, 941, 1487, 2113, 2357, 181, 191, 193, 223, 227, 263, 271, 283, 311, 337, 349, 359, 373, 379, 389, 421, 439, 449, 463, 467, 479, 547, 557, 643, 673, 677, 683, 691, 701, 769, 829, 853, 947, 1021, 1049, 1091, 1123, 1187, 1213, 1231, 1259, 1289, 1361, 1381, 1451, 1483, 1511, 1531, 1571, 1607, 1987, 2017, 2137, 2143, 2237, 2267, 2293, 2693, 2879, 3149, 3163, 3299, 3617, 3659, 3869, 4157, 4307, 4603, 4987, 5189, 5197, 5351, 5387, 5669, 6053, 6637, 6691, 7247, 7607, 7811, 8941, 9241, 10939, 11369, 12619, 13037, 13469, 13693, 17957, 18049, 20611, 20627, 20897, 21407, 25097, 28463, 28591, 28627, 33601, 33773, 40993, 41491, 49823, 53197, 89563, 193429, 252691, 256603, 264553]

def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProds (opens X)).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

def search : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && search fuel X Y N'
        else decide (N ∉ X) && search fuel (N :: X) Y N && search fuel X (N :: Y) N

theorem search_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      search fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [search] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hh : winOk X Y factors N (advance X Y N) = true ∧
            search fuel X Y (advance X Y N) = true := by
          simpa only [search, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact search_sound C fuel X Y (advance X Y N) hh.2 (extend C hs hh.1)
      · have hh : (N ∉ X ∧ search fuel (N :: X) Y N = true) ∧
            search fuel X (N :: Y) N = true := by
          simpa only [search, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact search_sound C fuel (N :: X) Y N hh.1.2 (incl hs hy hh.1.1)
        · exact search_sound C fuel X (N :: Y) N hh.2 (excl hs hy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem search_checked : search 128 [] [3, 17, 31, 61] 3 = true := by decide +kernel

theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 17, 31, 61] : List ℕ), y ∉ P) : False := by
  apply search_sound C 128 [] [3, 17, 31, 61] 3 search_checked
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Sole3FiveFourCertificate

namespace Erdos1052Sole3FiveEightCertificate

open Erdos1052Sole3FiveOddCertificate
  (subProds opens succProd St incl excl mem_subProds dvd_of_primes mem_opens succProd_eq prod_eq prod_mul_dvd pow_window weight_list)

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

def witnessProduct : ℕ := 138765715132984699742841459766368997597420924317841331004985552424571384066908188728029822474289051112632527998058640032287760365571968857137937807885457699950401931068486634056904836263964860569332903301199383430654498151865205944919575151478173647001852085117562286950865279847125674367001745023771868971225036871183690341760405620334459819123661367792467417152119278370912868982998257806784308554050571839257413342384112945057414092319731458488289278607980728701826079955937760813151248238459628815627526255

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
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
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg] using hlarge
    exact any_factor_sound hF

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

def upOk (X : List ℕ) : Bool := decide (2 * 6939 * X.prod ≤ 8192 * succProd X)

def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 4 == 0 then 2 else 3

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 8192 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 6939 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 8192 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 6939 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 4 ∣ 3 ^ a * s) : 3 ^ 4 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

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
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 17, 13, 19, 23, 29, 31, 53, 37, 41, 43, 59, 71, 47, 79, 173, 67, 97, 113, 73, 83, 89, 131, 61, 127, 211, 103, 109, 137, 151, 157, 167, 181, 191, 227, 233, 313, 761, 1129, 101, 107, 139, 163, 179, 197, 223, 229, 241, 257, 271, 277, 467, 541, 547, 557, 577, 673, 839, 1307, 1447, 1511, 1681, 199, 239, 251, 263, 293, 317, 331, 359, 367, 373, 389, 397, 401, 449, 457, 461, 479, 487, 491, 509, 593, 601, 631, 641, 653, 661, 677, 709, 821, 829, 883, 887, 1009, 1019, 1103, 1283, 1289, 1319, 1361, 1381, 1483, 1493, 1531, 1567, 1777, 1873, 1877, 1913, 1951, 2113, 2213, 2269, 2357, 2531, 2617, 2693, 3217, 3229, 3299, 3583, 4099, 4241, 4549, 4951, 4987, 5003, 5059, 5189, 5197, 5387, 5671, 6113, 6577, 6637, 6803, 7151, 7591, 8039, 8941, 9241, 10141, 10939, 12619, 12917, 14447, 16069, 16369, 16763, 18049, 19661, 21407, 21841, 22739, 26261, 28591, 28627, 33601, 33773, 36691, 41491, 44699, 50647, 56821, 58549, 62303, 74713, 193429]

def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProds (opens X)).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

def search : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && search fuel X Y N'
        else decide (N ∉ X) && search fuel (N :: X) Y N && search fuel X (N :: Y) N

theorem search_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      search fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [search] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hh : winOk X Y factors N (advance X Y N) = true ∧
            search fuel X Y (advance X Y N) = true := by
          simpa only [search, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact search_sound C fuel X Y (advance X Y N) hh.2 (extend C hs hh.1)
      · have hh : (N ∉ X ∧ search fuel (N :: X) Y N = true) ∧
            search fuel X (N :: Y) N = true := by
          simpa only [search, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact search_sound C fuel (N :: X) Y N hh.1.2 (incl hs hy hh.1.1)
        · exact search_sound C fuel X (N :: Y) N hh.2 (excl hs hy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem search_checked : search 144 [] [3, 11, 31, 43, 61, 257] 3 = true := by decide +kernel

theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 11, 31, 43, 61, 257] : List ℕ), y ∉ P) : False := by
  apply search_sound C 144 [] [3, 11, 31, 43, 61, 257] 3 search_checked
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Sole3FiveEightCertificate

namespace Erdos1052ThreeFiveOddCancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def fixedPrimes : Finset ℕ := {31, 61}

theorem fixed_forced {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    fixedPrimes ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 5) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by simp) 61 h61 (by norm_num)
  simp [fixedPrimes, Finset.insert_subset_iff, h31, h61]

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 128 * ∏ p ∈ P \ fixedPrimes, (p + 1) =
      2 ^ a * 243 * ∏ p ∈ P \ fixedPrimes, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ fixedPrimes, (p + 1)) = 1984 := by decide
  have hden : (∏ p ∈ fixedPrimes, p) = 1891 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha7 : 7 ≤ a)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 7 + d ∧ 2 ^ a + 1 = 3 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 81) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha7
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 7 = 128 by norm_num] at E
  nlinarith only [E]

theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha7 : 7 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha7 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 81 → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 3 ^ 4 by simpa using h3))
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 81) * ∏ q ∈ Q, q := by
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
    have hh : 3 ^ 5 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ 4 * 3 ∣ 3 ^ 4 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 4)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

theorem residual_excluded {P : Finset ℕ} (h3 : 3 ∉ P) :
    ∀ y ∈ ([3, 31, 61] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact h3 hyP
  all_goals exact hyW (by simp [fixedPrimes])

theorem excluded_branch {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : False := by
  have hW := fixed_forced ha hP E
  let Q := P \ fixedPrimes
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q := fixed_cancel hW E
  obtain ⟨s1, s3, s6, led⟩ := residual_facts ha (by omega : 7 ≤ a) hQ h3Q EQ
  have E256 : (2 ^ a + 1) * 256 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 243 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Sole3FiveOddCertificate.Ctx Q a :=
    { hP := hQ, E := E256, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  exact Erdos1052Sole3FiveOddCertificate.forest_contradiction C (residual_excluded h3)

end Erdos1052ThreeFiveOddCancellation

namespace Erdos1052ThreeFiveLowEvenCancellation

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
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    ({31, 61} : Finset ℕ) ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 5) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by simp) 61 h61 (by norm_num)
  simp [Finset.insert_subset_iff, h31, h61]

theorem exclude_two {a : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : False := by
  have hbase := base_forced hP E
  have h31 : 31 ∈ P := hbase (by simp)
  have h61 : 61 ∈ P := hbase (by simp)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 5) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 5 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) hseed
  have hW : ({5, 31, 61} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h5, h31, h61]
  let Q := P \ ({5, 31, 61} : Finset ℕ)
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have Estripped := E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at Estripped
  have hnum : (∏ p ∈ ({5, 31, 61} : Finset ℕ), (p + 1)) = 11904 := by decide
  have hden : (∏ p ∈ ({5, 31, 61} : Finset ℕ), p) = 9455 := by decide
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
  have C : Erdos1052Sole3FiveTwoCertificate.Ctx Q a :=
    { hP := hQ, E := Ecert, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  have hExcluded : ∀ y ∈ ([3, 5, 31, 61] : List ℕ), y ∉ Q := by
    intro y hy hmem
    obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h3 hyP
    all_goals exact hyW (by simp)
  exact Erdos1052Sole3FiveTwoCertificate.forest_contradiction C hExcluded

theorem exclude_four {a : ℕ} {P : Finset ℕ}
    (ha : a % 8 = 4) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : False := by
  have hbase := base_forced hP E
  have h31 : 31 ∈ P := hbase (by simp)
  have h61 : 61 ∈ P := hbase (by simp)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 5) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 17 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 4) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (by simp) hseed
  have hW : ({17, 31, 61} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h17, h31, h61]
  let Q := P \ ({17, 31, 61} : Finset ℕ)
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have Estripped := E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at Estripped
  have hnum : (∏ p ∈ ({17, 31, 61} : Finset ℕ), (p + 1)) = 35712 := by decide
  have hden : (∏ p ∈ ({17, 31, 61} : Finset ℕ), p) = 32147 := by decide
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
  have C : Erdos1052Sole3FiveFourCertificate.Ctx Q a :=
    { hP := hQ, E := Ecert, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  have hExcluded : ∀ y ∈ ([3, 17, 31, 61] : List ℕ), y ∉ Q := by
    intro y hy hmem
    obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h3 hyP
    all_goals exact hyW (by simp)
  exact Erdos1052Sole3FiveFourCertificate.forest_contradiction C hExcluded

theorem exclude_eight {a : ℕ} {P : Finset ℕ}
    (ha : a % 16 = 8) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : False := by
  have hbase := base_forced hP E
  have h31 : 31 ∈ P := hbase (by simp)
  have h61 : 61 ∈ P := hbase (by simp)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 5) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 257 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (by simp) hseed
  have h43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (by simp) 257 h257 (by norm_num)
  have h11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (by simp) 43 h43 (by norm_num)
  have hW : ({11, 31, 43, 61, 257} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h11, h31, h43, h61, h257]
  let Q := P \ ({11, 31, 43, 61, 257} : Finset ℕ)
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have Estripped := E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at Estripped
  have hnum : (∏ p ∈ ({11, 31, 43, 61, 257} : Finset ℕ), (p + 1)) = 270268416 := by decide
  have hden : (∏ p ∈ ({11, 31, 43, 61, 257} : Finset ℕ), p) = 229871851 := by decide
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
  have C : Erdos1052Sole3FiveEightCertificate.Ctx Q a :=
    { hP := hQ, E := Ecert, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  have hExcluded : ∀ y ∈ ([3, 11, 31, 43, 61, 257] : List ℕ), y ∉ Q := by
    intro y hy hmem
    obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3 hyP
    all_goals exact hyW (by simp)
  exact Erdos1052Sole3FiveEightCertificate.forest_contradiction C hExcluded

theorem excluded_low_even {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 0) (h16 : a % 16 ≠ 0) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : False := by
  have hcases : a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 := by omega
  rcases hcases with ht | hf | he
  · exact exclude_two ht hm hP h3 E
  · exact exclude_four hf hm hP h3 E
  · exact exclude_eight he hm hP h3 E

end Erdos1052ThreeFiveLowEvenCancellation

namespace CoreRootTransport

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩

theorem root_of_eight {m : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^m+1 ∧ r % 3 = 2 ∧ r % 16 = 1 := by
  obtain ⟨b,rfl⟩ := h8
  have ht : 2^(8*b) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod (2^8) b 3]
    norm_num
  have ht' : (2^(8*b)+1) % 3 = 2 := by omega
  obtain ⟨r,hr,hd,htwo⟩ := mod_three_factor _ ht'
  have hr2 : r ≠ 2 := by
    rintro rfl
    have he : 2 ∣ 2^(8*b) := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hd)
  have hpow : r ∣ (2^b)^(2^3)+1 := by
    rw [← pow_mul, Nat.mul_comm b]; exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hpow
  refine ⟨r,hr,hd,htwo,?_⟩
  norm_num at hk
  omega

theorem erase_budget {P : Finset ℕ} {r : ℕ} (hr : r ∈ P) (h3 : 3 ∣ r+1)
    (budget : ¬ 3^6 ∣ ∏ p ∈ P, (p+1)) : ¬ 3^5 ∣ ∏ p ∈ P.erase r, (p+1) := by
  intro h
  apply budget
  rw [← Finset.mul_prod_erase P (fun p => p+1) hr]
  exact (show 3 * 3^5 ∣ (r+1) * _ from Nat.mul_dvd_mul h3 h)

theorem erase_closed {P : Finset ℕ} {r : ℕ}
    (closed : ∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ P)
    (no_source : ∀ p ∈ P, ¬r ∣ p+1) :
    ∀ p ∈ P.erase r, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ P.erase r := by
  intro p hp q hq h2 h3 hd
  have hp' := Finset.mem_of_mem_erase hp
  exact Finset.mem_erase.mpr ⟨fun h => no_source p hp' (h ▸ hd), closed p hp' q hq h2 h3 hd⟩

end CoreRootTransport

namespace CoreHighSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ (D.map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def factorHints (k : ℕ) : ℕ :=
  (if k < 260 then (if k < 130 then (if k < 65 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 172657310737957709697705241052859763805258971952206878065041714245 else 4946145241523083032435) else (if k < 3 then 1948454178462957668475488327506695 else 92832585162032514612407193567084603390123892100561068012842765)) else (if k < 6 then (if k < 5 then 12416949806760979697496438277680937290434999274795 else 943428147481438432536692162639597679662388467376117769815) else (if k < 7 then 87467603979748447542428906565 else 552075410001589341410001791696646890983000070445))) else (if k < 12 then (if k < 10 then (if k < 9 then 205587342175775930872368240377169096993773794012384455 else 3130222361893570879776532973478679876250004626879185785) else (if k < 11 then 30284054365997365416635146457787789465 else 637857839338514712647415026829353062639119195782732142344985315)) else (if k < 14 then (if k < 13 then 30010165784274239806825875145627930150995 else 200144522937125006915194792856302686002149117768545074960070405) else (if k < 15 then 1090249989498849807503005364549481127057505991114117585 else 3195695568001292778009624320566040553795)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 3981306943258665898459869650997244520366146654965 else 1373862747911522944116581752207565123699145) else (if k < 19 then 529446445620608879316967399317792514018365 else 182638470365662128357946740850788911128396194873585)) else (if k < 22 then (if k < 21 then 453972499590617199430049173263248879936218815 else 9996337925280508723820377554811189187911559035969610295) else (if k < 23 then 70588467944455485103868891204163754807979865 else 73181741346416661533635174957300971448004032910404562171682615))) else (if k < 28 then (if k < 26 then (if k < 25 then 4713432331286602070692015766295 else 64862825925159417556342042133868882124720157395823464514592097297941076935) else (if k < 27 then 408421177580335595932597166871864730159928759886864942885 else 37940807716258725027713018055)) else (if k < 30 then (if k < 29 then 12201187189073039474263897267721475044009701665 else 32570256400526475871531167717380061940104099274648042087113809803661385) else (if k < 31 then 111647389832203280811200017358530487782642149671559435 else 141686716412421493549554123417123850163516375685))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 5901142046011644922765799133749050889154419233526535 else 68882501555231824599760278920611834485) else (if k < 35 then 11255157539789378936286129020487268909784468355 else 23795608325690486367237136349463870563079727892320324724625840123645)) else (if k < 38 then (if k < 37 then 5898291813015217079914189594867006995 else 40829604160876586638632685487510424790778760062715578352788355) else (if k < 39 then 598654092288516641964597555074590862032496696539543905995111191605 else 151063501352492329995111100800354798307755))) else (if k < 44 then (if k < 42 then (if k < 41 then 4746610478983182341886324918447581221345756665098985 else 86946716147647418852124748871993138446810870531193565) else (if k < 43 then 161867944679554031800926442093273836193191505530346065 else 1146164188869490653346835508976444349973902112600490306786784955)) else (if k < 46 then (if k < 45 then 3488495790726932301351185073759939366718455 else 29950110990312099260481566060522503241773815) else (if k < 47 then 12736585247360659269013577651181487556599100944695 else 2159860703735074789522460560142963678685)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 530711217722575374983740030701380348527038310597240900502545776520849505145 else 1138692014939651242848979567426598955349760661632453655) else (if k < 51 then 1951587483529144147786202500402576813753653663885 else 187220102373696794989951402467885951495)) else (if k < 54 then (if k < 53 then 20771593828010473679878115555801715 else 1350205453547032103844581209871364485856315) else (if k < 55 then 2622875402991718327524162784829583076298153763182048509365 else 6463353188607772819525854577152832090984003545))) else (if k < 60 then (if k < 58 then (if k < 57 then 2718599242703548306264104457911834928044555 else 16574870559575544523491481837474772757407755949040262054633226745) else (if k < 59 then 3174395662632271345409245404475419017756970362826394752660676279455 else 90965268254400084612854374975441259205)) else (if k < 62 then (if k < 61 then 82443822115774099286467205296707994343805 else 7955513829633532140223978413225571490008545) else (if k < 63 then 351738862324869996474996311159016389648339180728722765 else (if k < 64 then 129650801821587000148700950722117702344270855611545 else 756124179561559135740957885195855))))))) else (if k < 97 then (if k < 81 then (if k < 73 then (if k < 69 then (if k < 67 then (if k < 66 then 34484344465059269847837427307846547407920972905425982834534975966045 else 61256221850001828762707421044590049510028233576331187395) else (if k < 68 then 5380291245599384781268665203976489882311206472188354515 else 1885295848020042162786497822050224127332416246060242812015)) else (if k < 71 then (if k < 70 then 1343188770003545092181812443453406111088115 else 2651335711182861624741549489093755183507745) else (if k < 72 then 67158347604483056528396918835986028395018487027548730280185 else 18359974832448619525221677713411093014938565579637530615))) else (if k < 77 then (if k < 75 then (if k < 74 then 1349901863415218733199277555084956456014420021193305 else 1044106852433704494140468144813183260603095) else (if k < 76 then 979358305945046687321000560368592750305 else 116665771081478327118784886117350107978615)) else (if k < 79 then (if k < 78 then 287937897234683416755164632694716461814862544595691655 else 18024762082683426050434332523930730445) else (if k < 80 then 385059386519655469674673585965 else 987667371451198101519616535601711438316152555165)))) else (if k < 89 then (if k < 85 then (if k < 83 then (if k < 82 then 13799326745867890811694417192332916840218284542651925795066435785 else 1362937216743560072268882377418547006562149087695) else (if k < 84 then 11299068911348105387113371981881865566096082345 else 225278655931355113762838349094858754805)) else (if k < 87 then (if k < 86 then 31205827313708724312109276877744033949585 else 53320472430060760384811334271909201896315) else (if k < 88 then 14132166336132390597000034230826774091903998107709883610477664187495131215 else 1857887148113545377543734372197605305258262199035))) else (if k < 93 then (if k < 91 then (if k < 90 then 77590030849658430847954963730414022178233936520687852289438297857780605 else 85973431514212807742441545181614647092051155082403981627598193660835) else (if k < 92 then 90805025300370397480846525705205637552195 else 282682405477881584232681918724799037566884126240483621376194136592064167615)) else (if k < 95 then (if k < 94 then 7554118163224576724910685701311871705 else 141408442807120975484501232234622702350809505) else (if k < 96 then 73268163345854776605662935211104016098804635 else 495335061848868046301043703603720574730012440090235))))) else (if k < 113 then (if k < 105 then (if k < 101 then (if k < 99 then (if k < 98 then 6391063071133908060813520463841729812916855 else 587149148055695430241242774464175480075184186762605669955005) else (if k < 100 then 33625068003892265758387762258041015 else 1813946012237668203380016097318256505)) else (if k < 103 then (if k < 102 then 1328001994824099200894713773095134472085 else 1457771042545236231501546148297883253672533772413264385) else (if k < 104 then 1926300429455840481830527195455 else 163397247950692063546617690090407378600733572406833115))) else (if k < 109 then (if k < 107 then (if k < 106 then 426366029848762647207842996830043636895200590142843865585 else 48025811419703523810156440464979965901511411043005) else (if k < 108 then 2904411528710849299171340123457645 else 3446312782193111554148405543862159827827873757745)) else (if k < 111 then (if k < 110 then 1654317591967987668323294631093899951569924897335 else 173857346792126890368574979538328506120285) else (if k < 112 then 6510969101705765232709175103541873464961446605554489277014807994019765 else 229856734203765448955993998072374157370090731335)))) else (if k < 121 then (if k < 117 then (if k < 115 then (if k < 114 then 14784338538784428673516601327825488690351116266167244177327115 else 88709866013654749557723200010811393294207335) else (if k < 116 then 15409411903873162317430420533070334780115 else 3619857518415288860582508317375634827882145044895)) else (if k < 119 then (if k < 118 then 24676600270966646238312281205 else 3151304469364548378518315423745) else (if k < 120 then 48094471664638196622804143267448345 else 13129471407940609518835289081992124465760441075814020564465))) else (if k < 125 then (if k < 123 then (if k < 122 then 717203451446397775990135067735211062162163863849331856035 else 1503756319151575284186727371823583432195313858097995) else (if k < 124 then 5619349936395464082772157090448135081245257515 else 7969467825580802802756426893899393629648216914874116415)) else (if k < 127 then (if k < 126 then 741513301587330391177322305139115715177314521505 else 441031075597597580704169546541194388627913035) else (if k < 128 then 40634673941667001608675595666660609197915 else (if k < 129 then 197636565047753753915147612560050038496163893135 else 380577640038740153857160782678567242885)))))))) else (if k < 195 then (if k < 162 then (if k < 146 then (if k < 138 then (if k < 134 then (if k < 132 then (if k < 131 then 2169312899196858404455225847603569225446075711050295 else 560163993666976076605340420194454795482128151762485) else (if k < 133 then 105301906873467596910046245374665299285240192045 else 13704126366305912351909764122776276106686449811895)) else (if k < 136 then (if k < 135 then 892156709371857697131850653456379519638574365 else 1289072746069665375578880289645101565605500835) else (if k < 137 then 26635279737833390217403119830168323310619488505 else 28014692425703567375153993791343877729631911315))) else (if k < 142 then (if k < 140 then (if k < 139 then 2402465420763420759697899884700765 else 989564215386897762157037047502840169520880130495) else (if k < 141 then 9791610402087306886938903148089469900093118185090918192635 else 646870007080696091550283893265121051844027533985)) else (if k < 144 then (if k < 143 then 582635201590506993829575990315 else 27475877464446744472801996483905493797587297086786466362365) else (if k < 145 then 243211671230295455965436830921194945 else 911977945056831087554420633798429706504326565)))) else (if k < 154 then (if k < 150 then (if k < 148 then (if k < 147 then 1781531650811994621734912843094191615678399904194029097017545 else 2221433103000383328360831576961576665) else (if k < 149 then 6863473228436945765846440453770641085 else 75136250598710511079466417479385029191855387722090799795290505)) else (if k < 152 then (if k < 151 then 8528922491859038571772657849652440720978789676595 else 1067571637232482828627270185196436116056411135) else (if k < 153 then 960564398729857977202260068748054780437285601740505 else 1089570916574464291597671906540047223484833606641235))) else (if k < 158 then (if k < 156 then (if k < 155 then 3372339008567433524821592975699333192025982862763799456202899185 else 4407083167873421101153030885267676117793795) else (if k < 157 then 81254149584943339627276577232470862620964867084647385 else 33241237437480319910886106750330093294309459815)) else (if k < 160 then (if k < 159 then 26644147380090536788824438630075098022142093051666796539785 else 22171583306961936783878560929842381849283285) else (if k < 161 then 198045254173040689902278427935365685461804564310052345 else 70752183416352967600647092213026232300908631954935307205))))) else (if k < 178 then (if k < 170 then (if k < 166 then (if k < 164 then (if k < 163 then 196368567570503418264756870712953144780402295425562088895 else 53510388412154751405716562258206679784936581488289061092705) else (if k < 165 then 960994070977556608477991580631092972678401022873266372115 else 35701559155434731812706850113887496756034638600327906145)) else (if k < 168 then (if k < 167 then 152958876895893175774926820856295 else 31211763412521710195842836697038956022232144851813686787555) else (if k < 169 then 984495583503324455773332646874625528761591196268155 else 5527331866679802995366029244596182512758630887855))) else (if k < 174 then (if k < 172 then (if k < 171 then 57666043331907945887960661290365247649729754155 else 137429572407198821573420633019412427449412704912924755) else (if k < 173 then 19042707244417055597960703658251735 else 122683201793969404634844989190324594733088760087657705)) else (if k < 176 then (if k < 175 then 47972144972140947917761418943240655105459117500116969949554535 else 431390641951478598253924538444381809036052955) else (if k < 177 then 36212202090502557058511515587985134144592321809083355 else 246193771004595502759722990144929663361671003867204639638899198846410955)))) else (if k < 186 then (if k < 182 then (if k < 180 then (if k < 179 then 23473000561655435602774149726700471160814954122947815 else 1324567507100566962080124059514183591062290929041508818744955) else (if k < 181 then 1341779133126954016311804799737711555 else 5562409547085424535493563825948702138111940877393854423045)) else (if k < 184 then (if k < 183 then 1305327209543729333010651824676827699304339596235 else 9960035907375538124418883605) else (if k < 185 then 245879203510778306906565705258425668625545845 else 88910415146439701115009650997471269526056160689114187319648809495))) else (if k < 190 then (if k < 188 then (if k < 187 then 240913142319286975066412374995565830134049562544575455 else 3422245400623816265200560148755465) else (if k < 189 then 681053764469206362293967943035 else 1857491229652466825608656059595)) else (if k < 192 then (if k < 191 then 2646556250696231072402720826951692892978551415 else 22975803546946958072323621457701233268683702265305) else (if k < 193 then 66246766636382262901035702952659522238618660596349350495 else (if k < 194 then 1752648134542929112461430496920336455 else 3715653688272687698946380044272395717124394847801745))))))) else (if k < 227 then (if k < 211 then (if k < 203 then (if k < 199 then (if k < 197 then (if k < 196 then 24826270728858855997640099524371221863126591452425359205387415 else 5713803947765114446245) else (if k < 198 then 29273222969915585111502180562139091889654955805 else 2230831444018511378339920659268487354417783395786071362366535682365)) else (if k < 201 then (if k < 200 then 2055961989743206699904892388141715286132801135 else 426905316708821201732248389403795607406636708885) else (if k < 202 then 1881279955446909877610823495503637377161385038315676355 else 49556424599425801312576826505))) else (if k < 207 then (if k < 205 then (if k < 204 then 5198478512991571776776192385 else 60513599107396135925269257907695) else (if k < 206 then 55331688473572732443225239020132805656554019665 else 2035855010328013528332102486193834587885)) else (if k < 209 then (if k < 208 then 36396982852431861520885953021832147654245 else 919600401225948732067940264888761022676189515955) else (if k < 210 then 32150852423974099282685600781272522790280083945 else 152919548066830601164163055)))) else (if k < 219 then (if k < 215 then (if k < 213 then (if k < 212 then 20490957145614992440128167225092330054870430595 else 114439080364622508701478316221066200366055) else (if k < 214 then 16345211503527571927208701755 else 3166201826767766565866547481605890837536005)) else (if k < 217 then (if k < 216 then 964351428454823562921343869004112978197615995 else 1979173759488409323064087185178218111093345) else (if k < 218 then 5050909858655697365898928888628710283540703892374627634409539455 else 1284534411963880379453710673607167439765))) else (if k < 223 then (if k < 221 then (if k < 220 then 106292044932870929476134175981434689500959881229735 else 5152647858204233681626016685) else (if k < 222 then 34363750438398425614266601245881892417893850917895 else 4528631263703744545693862422390485)) else (if k < 225 then (if k < 224 then 6162887815036640978021187703942695 else 292154668707823082708120355847065) else (if k < 226 then 13528052895980594507206053917247259163773155 else 29370038985362203310450460990438115147884266727257540575349672976877845))))) else (if k < 243 then (if k < 235 then (if k < 231 then (if k < 229 then (if k < 228 then 130797126152395988527344556410499535196196104866947674556872580098600285 else 269270189544572415811220959573916759205683760902254914345) else (if k < 230 then 7581341928267867269128580004203141519219613338179517745 else 636277175527040634853286913365933731780779283069089277849605)) else (if k < 233 then (if k < 232 then 70075166945704423513379901286755 else 254792687685810969266485289313082570151591865) else (if k < 234 then 486002526709580166816345023313360394182111204465 else 1064291223060267768392981966656519078995606015))) else (if k < 239 then (if k < 237 then (if k < 236 then 8700519446156729214109469475684696169065 else 8923165767661213862959473176371910715) else (if k < 238 then 8490721714320843636543535591654978515 else 23687717560488154871697765071720263155787002537015)) else (if k < 241 then (if k < 240 then 163681601978346290352105364519041154322953585095 else 10149115461889308844913559268831242344748837983663034015) else (if k < 242 then 74100608186195414905576704068915055 else 23867287964377869433179517675395448903935)))) else (if k < 251 then (if k < 247 then (if k < 245 then (if k < 244 then 1061024826462588622535986607156570324457586633661858290083105 else 267022059284245142977052426058671085) else (if k < 246 then 89590042111437538572896324132350316625241056412946205 else 20967104372350711809117836962535636197182851962070865)) else (if k < 249 then (if k < 248 then 525924072938689421995890032681096706814665 else 863788432584872226261046089456724269429549404089935) else (if k < 250 then 1206863217647044559795191763144480383929476829612573075271155 else 3510533863279843853382480675813549411453539752247227095))) else (if k < 255 then (if k < 253 then (if k < 252 then 1294451574902381607718630583714805922994139202185 else 745467844952890431318070015815) else (if k < 254 then 5582600655228088885973513395835218731314859013124969718361019325922545 else 98170654020525586627003573558563054144725288355)) else (if k < 257 then (if k < 256 then 571165343667445382978534417474534257487295 else 820531666268923377050924462139569053712692522776191020310599155) else (if k < 258 then 27674948639492757906018626461752653356905 else (if k < 259 then 11251749948091245608604280947255 else 224995358691607743322863383771734188765))))))))) else (if k < 390 then (if k < 325 then (if k < 292 then (if k < 276 then (if k < 268 then (if k < 264 then (if k < 262 then (if k < 261 then 1306200036109335015192414315430755 else 2403279670691465277149142705) else (if k < 263 then 6898579734963167748025871707365 else 9584495629381144097460078778619085)) else (if k < 266 then (if k < 265 then 64057414499518825905565525172759438745470380768485 else 777398387510083749632406142742481693875166189296391078816735) else (if k < 267 then 2972953271478863708614836619638280925055135 else 134193846149228911008461269948239728060749132391410364943195))) else (if k < 272 then (if k < 270 then (if k < 269 then 761339208341755669285350686439699155717798424232798893885 else 120970793653117128118749917511410499641456159475165) else (if k < 271 then 4640570106013051562280606433937376195 else 6797361915373150848904393892231638715013846465)) else (if k < 274 then (if k < 273 then 208872506973044637294579988209767650361147595439989015 else 69152554966060078088160585) else (if k < 275 then 35455514751636853954152628777396448728455 else 603324592203228353418389640092646550563622529685)))) else (if k < 284 then (if k < 280 then (if k < 278 then (if k < 277 then 274686100958942502877677088741226435938924725166713795 else 8684498188814038612031464307928592763335985895) else (if k < 279 then 4238302174563530487206080869894364886589966267906904018965 else 8119228356033601434053703868530885151428869314262595)) else (if k < 282 then (if k < 281 then 396524186069244980974969076503697585201145 else 21699242729001259705931823819525391116549306452667254702132374002735) else (if k < 283 then 20958956215066952804516451249712482302744670799910709890592435 else 14251203838046697570493951924813395))) else (if k < 288 then (if k < 286 then (if k < 285 then 108350824960278437387235222504767143418928902889645105 else 54462127376658416258739971594641589553178517076106455) else (if k < 287 then 48226487552857236556119379204116105 else 3047843444950876078846034287929117458412735)) else (if k < 290 then (if k < 289 then 22957640247058444160359305159275295 else 80364643571733728665466930310557284999893562376302453189305) else (if k < 291 then 499023891890361448688092096090136480630941178576643566985 else 266242587592184638753008432335968959585))))) else (if k < 308 then (if k < 300 then (if k < 296 then (if k < 294 then (if k < 293 then 100258918541793501415569492184649910472810935 else 8169188988531692080439867978007574123155916496360078585982885) else (if k < 295 then 733940374000554159364948814217616206602355 else 70227890516835565876733247639369376900825401004518702667185)) else (if k < 298 then (if k < 297 then 728161266113864839624589936104819883785996665 else 1126982002793725009870587240450705500521814002509553630695165) else (if k < 299 then 907280924034442527864360988266848534288792535 else 12488097579727353463290948094017547172085))) else (if k < 304 then (if k < 302 then (if k < 301 then 779493721215094927458943476806937982029345861024463037955 else 8987359199072682140177299409985868266437220851129125357932714885) else (if k < 303 then 1505364219372583435498524024256202985522171555 else 2975804660483307545095239860903544465)) else (if k < 306 then (if k < 305 then 804637387491735552911436720413419416049027882434606105 else 13105957929025900908614650005) else (if k < 307 then 587922743384725114905 else 55280323333646461142725387755)))) else (if k < 316 then (if k < 312 then (if k < 310 then (if k < 309 then 261953890691760514470031846540667136477265286135955345 else 6211986946648028962119652060399307044110186674558985) else (if k < 311 then 9870495436565432514159425792977431135 else 72988510835987881038049002347088710421572127172600493655)) else (if k < 314 then (if k < 313 then 58417707573021268583922844904477259643845855 else 3161196146012560324010575368135) else (if k < 315 then 29161220201909916737311359193594500435 else 339626475119865511865496066755943045))) else (if k < 320 then (if k < 318 then (if k < 317 then 835737177422463622480651319607765 else 52356949520805170117002012621537210264522150485) else (if k < 319 then 668924913857208300150879483645 else 3994754247246681675697582636995)) else (if k < 322 then (if k < 321 then 145717785455190634274834131722348209416204485 else 382742101921398708681045542017456947678944085) else (if k < 323 then 1653196479606134145575866816850611093752016755 else (if k < 324 then 1244201752869694903952522038427241980384642980778000228265 else 12819182481345614160105627195521504863595227929161562705))))))) else (if k < 357 then (if k < 341 then (if k < 333 then (if k < 329 then (if k < 327 then (if k < 326 then 114887693575975816285543983866764859137816980925592902665 else 818582408492841536419865518533243144860955) else (if k < 328 then 52614744560888805633214522063656827786251081060718685 else 2773860025144282100244296715)) else (if k < 331 then (if k < 330 then 1695020063617436688167564588636789506637606348016491227532865 else 34544227801520878895436535244286423278167873155) else (if k < 332 then 2075176121315449080121378693231257553195025341319003140965 else 57336728763181654283278076295))) else (if k < 337 then (if k < 335 then (if k < 334 then 13602834732472727394071139535168932046661304007224150938968216365 else 21923035036020626943252557889068161459381395) else (if k < 336 then 41225632303205714737049596807360818261599713380513106888196557305 else 19092275366552678885969607626548155)) else (if k < 339 then (if k < 338 then 2531407930588756013059440733745982795 else 920549608420026585) else (if k < 340 then 88959520404855916795334053974347266545007963093095 else 2257554717305072484622488684110310387314174643030778082155935)))) else (if k < 349 then (if k < 345 then (if k < 343 then (if k < 342 then 99896238595909502815419175811309888561449102214565 else 1083564672619151690782815) else (if k < 344 then 13726886651439349049358860017228499558262554618661783015 else 109719362273855915262154282646282216460381396705)) else (if k < 347 then (if k < 346 then 890623728286520819578213788166605 else 55805078376808588945866608874630137445) else (if k < 348 then 1881275084097241451229497341455 else 1140352287435289871339008040588013855))) else (if k < 353 then (if k < 351 then (if k < 350 then 486989865062735003284411303779071146463393115 else 504553450320600714485252013047835) else (if k < 352 then 206818231114793516150615684252302669544119115177844195198076485 else 9203088929888166636946554377860915562015955)) else (if k < 355 then (if k < 354 then 3078641254217738532248869521004115323635 else 192002551625262512724268506812985) else (if k < 356 then 3746679968058213647755258504826486501345579535 else 5030450310170257060942202833960735618241243167588627687718261385))))) else (if k < 373 then (if k < 365 then (if k < 361 then (if k < 359 then (if k < 358 then 7164748258150908968837077943520626167949273405488741877826358893915 else 1760838467189382461632811114299928665941698944552992645) else (if k < 360 then 645293559104822836626738361797853039584008454739765740426504705 else 11820914857727051601772556986686620845228995)) else (if k < 363 then (if k < 362 then 1460257146030843706572751039922201595 else 896092209183113086537595916499057846879305) else (if k < 364 then 48309699354404160968522548418961939870960919540886013915 else 466222988947451591753656346283935677198773182239009385445))) else (if k < 369 then (if k < 367 then (if k < 366 then 54750669549225562751712082274505385609045827804306498916365 else 1675875757055522063369746185722008245314394055785) else (if k < 368 then 83193654073033282357986210939135 else 87524594914780324300483735907252082599096538555)) else (if k < 371 then (if k < 370 then 5294223474108872740016436015147848655104794485 else 214780354022934601227051497577173581710108043927399905) else (if k < 372 then 133009079756527493437998070456160076884996332358706915 else 762447402965703287997446317035)))) else (if k < 381 then (if k < 377 then (if k < 375 then (if k < 374 then 4715445235950899211358905 else 142377965415152075970465342255324804882282442545) else (if k < 376 then 186959698548002186484141723476346296785143460469535 else 59547406750860281955727932495360235695)) else (if k < 379 then (if k < 378 then 30849591793245006837879245565668791948142964748245 else 273513564930029910806456895883301548172460839725545) else (if k < 380 then 348702658389251049847060542402385001170261665 else 22553684699476955769513950385002003205))) else (if k < 385 then (if k < 383 then (if k < 382 then 543774556932275073514470921686937070545285 else 352338147365647108130360655217262805) else (if k < 384 then 8290527983036471528805000433816269869420101215 else 1199265025437451957063574996186161438052695605)) else (if k < 387 then (if k < 386 then 18963120208520791886771266585165143320559792502810855283805 else 791061001397282910340630139147992962406295078898797675163015) else (if k < 388 then 229554524154862323184695185957400179922395246295 else (if k < 389 then 116468095586653149489248249635541427961505863744572815998474515 else 3648849721197982198482585)))))))) else (if k < 455 then (if k < 422 then (if k < 406 then (if k < 398 then (if k < 394 then (if k < 392 then (if k < 391 then 1641936621539714842356010421942884519136985 else 6504208216138461939948162083953540961546168088136189905) else (if k < 393 then 8822740557594959222289131288194645215119690914312515 else 184714282686702634577782436323640007620295)) else (if k < 396 then (if k < 395 then 4912912432654634555361200117953627762863514916030231600736645 else 1113383975830117594569596233261046618773270825863765) else (if k < 397 then 2455332301061967034319980334235240237203505721147995 else 245661233561847738548773872662581832489407622129378464564395641448969883965))) else (if k < 402 then (if k < 400 then (if k < 399 then 1179736847191562635598672427290685642089233648635 else 51265943055315709817360390224176273195) else (if k < 401 then 109301335893428501143677093585278378036063997557535 else 114760660771731212209048589420904252229978005)) else (if k < 404 then (if k < 403 then 10259664214040569733784690289953880745258715007416705 else 210540057248109145275148063602173205) else (if k < 405 then 120778577838983439736537381341529327935 else 15826888191082305346668348035469301383560355)))) else (if k < 414 then (if k < 410 then (if k < 408 then (if k < 407 then 1900137629205471789207600119601091165725889245 else 25645968793845373373170244133049573138436333417565) else (if k < 409 then 3337141450168442814818827527930308655697275639405 else 4259937010737769108295421887811332535)) else (if k < 412 then (if k < 411 then 403890561374267452834302505036485 else 5178759178526375009314607556004319265255) else (if k < 413 then 82866300000240466346119502503667977516568913247655332552695 else 21296519051675139427257311928745881855))) else (if k < 418 then (if k < 416 then (if k < 415 then 4989697925881281710996356837146890927192123375594955 else 762615359793466080474371055527743495968223713435) else (if k < 417 then 97486508731520035705951250995421300102891584736206327365 else 752834405753097543748429226993467735636061225952881830965)) else (if k < 420 then (if k < 419 then 26148991189562339198439167320029601118055 else 1974144899551441099688728120071059693425146613785) else (if k < 421 then 22524580460170437402160268758019066925109417883749155 else 66349434518485088271409907290144785610657106912985))))) else (if k < 438 then (if k < 430 then (if k < 426 then (if k < 424 then (if k < 423 then 12149310210168514481535393196408245 else 5781260881446807799125223541780154875386703651235) else (if k < 425 then 2341047375809920238636930018397306896048121700905 else 2347209766845130256023609211902115445381813653531985)) else (if k < 428 then (if k < 427 then 61369780116376728899503242183823711880414763826562535 else 19123505702280144714830215935) else (if k < 429 then 506553802174869460557894658495887167233563276038502945 else 33986060916658820293303704631734958128729585855))) else (if k < 434 then (if k < 432 then (if k < 431 then 4009095693679780565947090064338620311647608816885 else 422306918265752980836166087923350607742304445) else (if k < 433 then 43736081662613160353850755301505246046048959713861794178885 else 3464944080047168722678225441441713563441625585)) else (if k < 436 then (if k < 435 then 1544517642075191407604083418567885053235544989003745 else 204290280086138860742556726983685) else (if k < 437 then 11595686316640889352020472708683985350872274322323085 else 14896044992533708599945977665538609348481616460085)))) else (if k < 446 then (if k < 442 then (if k < 440 then (if k < 439 then 19808245148205683399765417581395812936852629215355526634379978092014785778441066985 else 1448919238511876526718621395137344761631923303555) else (if k < 441 then 14869203107483818422328217361448305 else 486941586936151617970608374546022963025005)) else (if k < 444 then (if k < 443 then 589527841922113200659504582323660569669048076095 else 957010298075727143947089132294980757985389735) else (if k < 445 then 6374215194101797483753306263664395 else 4559000121939790287509767581958316550312746301031287495))) else (if k < 450 then (if k < 448 then (if k < 447 then 306416046611034401600137237578335501085 else 1914121614827325644324443290324938826833425185608285604727967355) else (if k < 449 then 8744457340071530389150108084655705865 else 2795338976010567500380728822521824820999044251665774119497574415821845)) else (if k < 452 then (if k < 451 then 86327358667540382529360777249791089995 else 2513817554481493486341684592576213161908715) else (if k < 453 then 48970758694598408471493524835 else (if k < 454 then 29377216605634067315054249371200103799865 else 20391297070539172642433061246025090455))))))) else (if k < 488 then (if k < 471 then (if k < 463 then (if k < 459 then (if k < 457 then (if k < 456 then 53881692011983233296738534287196799581266699783965 else 681805476742552533083562097056431649172675290912299609024565) else (if k < 458 then 7631590184798455703737591776271706731730022495 else 13316117759059977833261668455)) else (if k < 461 then (if k < 460 then 291250401885413827343843482876416929893562109172995 else 2237187366593274849675391590406597899584455607102955) else (if k < 462 then 127639387227153672474436698296779166900414955260644005 else 909499051265382746821171712824742184977062814655))) else (if k < 467 then (if k < 465 then (if k < 464 then 870864246198971607653877820800345550086573893415 else 100999467682259727984243596282894952585) else (if k < 466 then 14623115704907915016726915 else 249383508059704443714382609375008037519402956036597326039663205)) else (if k < 469 then (if k < 468 then 2634063625548052726980657312554562615 else 70636399721936862093372933476015642585864022523506465) else (if k < 470 then 184425941675275530512516584486812015244905 else 575532918067208688420817327783267772154027340870334473485)))) else (if k < 479 then (if k < 475 then (if k < 473 then (if k < 472 then 11969070273388857281390984403400622105521835099744639955 else 25055573045048980042739240170612603602523888562825501688129838349202465) else (if k < 474 then 267881613460908791344186552202346737161935 else 198166989427379282027626193252034090150932805)) else (if k < 477 then (if k < 476 then 1529096455170896095057164902972574947759208648165 else 31819196444437231885038956595929013301751592435) else (if k < 478 then 3928386910149330667613625063332175138786314188368541619573505 else 131382390833919641713620164837517711300960083235))) else (if k < 483 then (if k < 481 then (if k < 480 then 1902625525836555767568720081347517927995023528860435 else 23521569681951495650269922846079773660279286020745) else (if k < 482 then 3544559326677673907919254463322658008303155 else 267524467764428938695693877215968690547424914915)) else (if k < 485 then (if k < 484 then 4126468419235378812902465767594057532921955495 else 30413327901730781751387468465425840014206026727752805) else (if k < 486 then 81653758673602735234196136555 else (if k < 487 then 9868273169673203236054988827056369255 else 2254292189548914515980181445901272615)))))) else (if k < 504 then (if k < 496 then (if k < 492 then (if k < 490 then (if k < 489 then 3764784912248095020897211362499701690179842733252242335 else 22424874994912558362252786898282613892563790112979904844759335) else (if k < 491 then 15822488151268253315625749290442738005553571427005 else 433132493160714257639881623820968167102421802935)) else (if k < 494 then (if k < 493 then 162288938801499913989476229612618019339665 else 1272648094170840207062087887048126463847690933228945) else (if k < 495 then 3515224098334367284815695647203209778075920715 else 7373161360804476761636509164009237999883436865))) else (if k < 500 then (if k < 498 then (if k < 497 then 6739086807986247536327692977135345 else 46386617807256829675920194074894510672984398708465) else (if k < 499 then 19387894265158481880236532982085923305929960954643705 else 3605453352425866278306856529265538116696495)) else (if k < 502 then (if k < 501 then 652302500357055099903393573402570576620978235 else 4256277528207852199680905392445140990698026487975600626668259031739351786755) else (if k < 503 then 125882290970798123485376202592593484016336159825737045936145251815 else 6149767338742160265666037573045781805)))) else (if k < 512 then (if k < 508 then (if k < 506 then (if k < 505 then 37933138234095005075890765083139081068603370034067357465 else 475791694052491427542961384422476133129742256984189730605) else (if k < 507 then 12135892240459271372532564245623385069905320007575165 else 1264528158929710125938693163523987329924015)) else (if k < 510 then (if k < 509 then 29112293117304497841513132190353172025841465 else 14807382388349571224781207697525981980549808275796545) else (if k < 511 then 26928265389211217418584111711573818965 else 2120238371140073309090688324034965677733174253011345))) else (if k < 516 then (if k < 514 then (if k < 513 then 1052766880281450290184075964717914013711075065 else 758793772568131489892580301230889214410232955) else (if k < 515 then 35471780499817606435857144507031606618546105117698394554615 else 7408644123446028996453179874615)) else (if k < 518 then (if k < 517 then 1555250366992769054255537477836026557415 else 105779846408331246730217963059801065) else (if k < 519 then 1006330052858098018632464647054596050745 else (if k < 520 then 271566372139576147962809516029559760195 else 1))))))))))

def retryHint (v : ℕ) : ℕ :=
  (if v < 3281 then (if v < 429 then (if v < 145 then (if v < 85 then (if v < 51 then (if v < 33 then (if v < 21 then (if v == 15 then 3 else 1) else (if v == 21 then 3 else 1)) else (if v < 35 then (if v == 33 then 3 else 1) else (if v < 39 then (if v == 35 then 5 else 1) else (if v == 39 then 3 else 1)))) else (if v < 57 then (if v < 55 then (if v == 51 then 3 else 1) else (if v == 55 then 5 else 1)) else (if v < 65 then (if v == 57 then 3 else 1) else (if v < 77 then (if v == 65 then 5 else 1) else (if v == 77 then 7 else 1))))) else (if v < 115 then (if v < 95 then (if v < 91 then (if v == 85 then 5 else 1) else (if v == 91 then 7 else 1)) else (if v < 105 then (if v == 95 then 5 else 1) else (if v < 111 then (if v == 105 then 3 else 1) else (if v == 111 then 3 else 1)))) else (if v < 133 then (if v < 119 then (if v == 115 then 5 else 1) else (if v == 119 then 7 else 1)) else (if v < 141 then (if v == 133 then 7 else 1) else (if v < 143 then (if v == 141 then 3 else 1) else (if v == 143 then 11 else 1)))))) else (if v < 253 then (if v < 205 then (if v < 165 then (if v < 161 then (if v == 145 then 5 else 1) else (if v == 161 then 7 else 1)) else (if v < 187 then (if v == 165 then 3 else 1) else (if v < 203 then (if v == 187 then 11 else 1) else (if v == 203 then 7 else 1)))) else (if v < 217 then (if v < 215 then (if v == 205 then 5 else 1) else (if v == 215 then 5 else 1)) else (if v < 221 then (if v == 217 then 7 else 1) else (if v < 231 then (if v == 221 then 13 else 1) else (if v == 231 then 3 else 1))))) else (if v < 295 then (if v < 265 then (if v < 255 then (if v == 253 then 11 else 1) else (if v == 255 then 3 else 1)) else (if v < 273 then (if v == 265 then 5 else 1) else (if v < 285 then (if v == 273 then 3 else 1) else (if v == 285 then 3 else 1)))) else (if v < 381 then (if v < 301 then (if v == 295 then 5 else 1) else (if v == 301 then 7 else 1)) else (if v < 395 then (if v == 381 then 3 else 1) else (if v < 407 then (if v == 395 then 5 else 1) else (if v == 407 then 11 else 1))))))) else (if v < 1541 then (if v < 1011 then (if v < 551 then (if v < 447 then (if v < 437 then (if v == 429 then 3 else 1) else (if v == 437 then 19 else 1)) else (if v < 455 then (if v == 447 then 3 else 1) else (if v < 497 then (if v == 455 then 5 else 1) else (if v == 497 then 7 else 1)))) else (if v < 703 then (if v < 627 then (if v == 551 then 19 else 1) else (if v == 627 then 3 else 1)) else (if v < 803 then (if v == 703 then 19 else 1) else (if v < 935 then (if v == 803 then 11 else 1) else (if v == 935 then 5 else 1))))) else (if v < 1135 then (if v < 1055 then (if v < 1023 then (if v == 1011 then 3 else 1) else (if v == 1023 then 3 else 1)) else (if v < 1081 then (if v == 1055 then 5 else 1) else (if v < 1131 then (if v == 1081 then 23 else 1) else (if v == 1131 then 3 else 1)))) else (if v < 1247 then (if v < 1235 then (if v == 1135 then 5 else 1) else (if v == 1235 then 5 else 1)) else (if v < 1495 then (if v == 1247 then 29 else 1) else (if v < 1517 then (if v == 1495 then 5 else 1) else (if v == 1517 then 37 else 1)))))) else (if v < 2291 then (if v < 1785 then (if v < 1643 then (if v < 1577 then (if v == 1541 then 23 else 1) else (if v == 1577 then 19 else 1)) else (if v < 1645 then (if v == 1643 then 31 else 1) else (if v < 1767 then (if v == 1645 then 5 else 1) else (if v == 1767 then 3 else 1)))) else (if v < 2167 then (if v < 1937 then (if v == 1785 then 3 else 1) else (if v == 1937 then 13 else 1)) else (if v < 2233 then (if v == 2167 then 11 else 1) else (if v < 2255 then (if v == 2233 then 7 else 1) else (if v == 2255 then 5 else 1))))) else (if v < 2983 then (if v < 2515 then (if v < 2415 then (if v == 2291 then 29 else 1) else (if v == 2415 then 3 else 1)) else (if v < 2627 then (if v == 2515 then 5 else 1) else (if v < 2651 then (if v == 2627 then 37 else 1) else (if v == 2651 then 11 else 1)))) else (if v < 3045 then (if v < 3003 then (if v == 2983 then 19 else 1) else (if v == 3003 then 3 else 1)) else (if v < 3245 then (if v == 3045 then 3 else 1) else (if v < 3255 then (if v == 3245 then 5 else 1) else (if v == 3255 then 3 else 1)))))))) else (if v < 40755 then (if v < 9541 then (if v < 4573 then (if v < 3731 then (if v < 3431 then (if v < 3311 then (if v == 3281 then 17 else 1) else (if v == 3311 then 7 else 1)) else (if v < 3551 then (if v == 3431 then 47 else 1) else (if v < 3647 then (if v == 3551 then 53 else 1) else (if v == 3647 then 7 else 1)))) else (if v < 4123 then (if v < 3795 then (if v == 3731 then 7 else 1) else (if v == 3795 then 3 else 1)) else (if v < 4371 then (if v == 4123 then 7 else 1) else (if v < 4403 then (if v == 4371 then 3 else 1) else (if v == 4403 then 7 else 1))))) else (if v < 6583 then (if v < 5587 then (if v < 4935 then (if v == 4573 then 17 else 1) else (if v == 4935 then 3 else 1)) else (if v < 5863 then (if v == 5587 then 37 else 1) else (if v < 6015 then (if v == 5863 then 11 else 1) else (if v == 6015 then 3 else 1)))) else (if v < 6851 then (if v < 6601 then (if v == 6583 then 29 else 1) else (if v == 6601 then 7 else 1)) else (if v < 8857 then (if v == 6851 then 13 else 1) else (if v < 9471 then (if v == 8857 then 17 else 1) else (if v == 9471 then 3 else 1)))))) else (if v < 20867 then (if v < 12395 then (if v < 11741 then (if v < 11543 then (if v == 9541 then 7 else 1) else (if v == 11543 then 7 else 1)) else (if v < 11935 then (if v == 11741 then 59 else 1) else (if v < 12013 then (if v == 11935 then 5 else 1) else (if v == 12013 then 41 else 1)))) else (if v < 17617 then (if v < 14663 then (if v == 12395 then 5 else 1) else (if v == 14663 then 11 else 1)) else (if v < 17871 then (if v == 17617 then 79 else 1) else (if v < 19303 then (if v == 17871 then 3 else 1) else (if v == 19303 then 97 else 1))))) else (if v < 28985 then (if v < 22011 then (if v < 21311 then (if v == 20867 then 7 else 1) else (if v == 21311 then 101 else 1)) else (if v < 24487 then (if v == 22011 then 3 else 1) else (if v < 26365 then (if v == 24487 then 47 else 1) else (if v == 26365 then 5 else 1)))) else (if v < 29183 then (if v < 28991 then (if v == 28985 then 5 else 1) else (if v == 28991 then 53 else 1)) else (if v < 33015 then (if v == 29183 then 7 else 1) else (if v < 39071 then (if v == 33015 then 3 else 1) else (if v == 39071 then 89 else 1))))))) else (if v < 152731 then (if v < 82705 then (if v < 57407 then (if v < 49583 then (if v < 45731 then (if v == 40755 then 3 else 1) else (if v == 45731 then 7 else 1)) else (if v < 53663 then (if v == 49583 then 179 else 1) else (if v < 57395 then (if v == 53663 then 103 else 1) else (if v == 57395 then 5 else 1)))) else (if v < 75601 then (if v < 70863 then (if v == 57407 then 7 else 1) else (if v == 70863 then 3 else 1)) else (if v < 79097 then (if v == 75601 then 19 else 1) else (if v < 79721 then (if v == 79097 then 19 else 1) else (if v == 79721 then 29 else 1))))) else (if v < 100415 then (if v < 83603 then (if v < 82731 then (if v == 82705 then 5 else 1) else (if v == 82731 then 3 else 1)) else (if v < 92345 then (if v == 83603 then 13 else 1) else (if v < 98687 then (if v == 92345 then 5 else 1) else (if v == 98687 then 29 else 1)))) else (if v < 116183 then (if v < 111435 then (if v == 100415 then 5 else 1) else (if v == 111435 then 3 else 1)) else (if v < 140911 then (if v == 116183 then 223 else 1) else (if v < 140927 then (if v == 140911 then 29 else 1) else (if v == 140927 then 53 else 1)))))) else (if v < 890015 then (if v < 312823 then (if v < 170495 then (if v < 159443 then (if v == 152731 then 163 else 1) else (if v == 159443 then 17 else 1)) else (if v < 190165 then (if v == 170495 then 5 else 1) else (if v < 226803 then (if v == 190165 then 5 else 1) else (if v == 226803 then 3 else 1)))) else (if v < 453607 then (if v < 447051 then (if v == 312823 then 7 else 1) else (if v == 447051 then 3 else 1)) else (if v < 610663 then (if v == 453607 then 7 else 1) else (if v < 759035 then (if v == 610663 then 313 else 1) else (if v == 759035 then 5 else 1))))) else (if v < 3560063 then (if v < 2108031 then (if v < 1501183 then (if v == 890015 then 5 else 1) else (if v == 1501183 then 1361 else 1)) else (if v < 2260715 then (if v == 2108031 then 3 else 1) else (if v < 2606797 then (if v == 2260715 then 5 else 1) else (if v == 2606797 then 17 else 1)))) else (if v < 50321407 then (if v < 19527847 then (if v == 3560063 then 13 else 1) else (if v < 39093215 then (if v == 19527847 then 17389 else 1) else (if v == 39093215 then 5 else 1))) else (if v < 102847615 then (if v == 50321407 then 22739 else 1) else (if v < 870670535 then (if v == 102847615 then 5 else 1) else (if v == 870670535 then 5 else 1)))))))))

def comp (v : ℕ) : Bool :=
  let g := Nat.gcd v (factorHints ((v / 2) % 521))
  let d := if g == v then retryHint v else g
  Nat.blt 1 d && Nat.blt d v && (v % d == 0)

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 6 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  root : ∃ r ∈ P, r % 3 = 2 ∧ r % 2097152 = 1
  hm : 64 ≤ m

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

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false :=
  no_factor hp _

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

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

def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 243 == 0 && !(X.any fun p => p % 3 == 2 && p % 2097152 == 1)

theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False := by
  obtain ⟨r,hr,h3,hm⟩ := C.root
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  have hn : r ∉ X := by
    intro hin
    have he : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
      List.any_eq_true.mpr ⟨r,hin,by simp [h3,hm]⟩
    simp_all
  have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hr)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hn)
  rw [Finset.prod_singleton] at hd
  apply C.led
  have hshift : 3 ∣ r+1 := by omega
  exact (show 3 * 243 ∣ (r+1)*succProd X from
    Nat.mul_dvd_mul hshift (Nat.dvd_of_mod_eq_zero hc.1)).trans hd

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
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
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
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
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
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
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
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
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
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
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || reserveOk X S || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search holes f X (y :: Y) N O S Pi r

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · exact reserve_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

end CoreHighSearch

namespace CoreHighSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

set_option maxHeartbeats 1500000 in
theorem initial {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 64 ≤ padicValNat 2 n)
    (hbig : 1048576 ∣ padicValNat 2 n) :
    ∃ P, Ctx P (padicValNat 2 n) ∧ St P [61,31] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hm8 : 8 ∣ m := (by decide : 8 ∣ 1048576).trans hbig
  obtain ⟨r,hr,hd,hr3,h16⟩ := CoreRootTransport.root_of_eight (by omega) hm8
  have hr2 : r ≠ 2 := by omega
  obtain ⟨b,hb⟩ := hbig
  have hd' : r ∣ (2^b)^(2^20)+1 := by
    rw [← pow_mul, Nat.mul_comm b]
    change r ∣ 2^(1048576*b)+1
    rwa [← hb]
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hd'
  norm_num at hk
  have rem (x y : ℕ) (hxy : x = y*2097152+1) : x % 2097152 = 1 := by omega
  have hr21 := rem r k hk
  have hrP : r ∈ P := S2 r hr hr2 (hn3 (by omega)) hd
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 * 3 ^ 5 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) :=
      (show 3 ^ 6 ∣ _ from hd).mul_left _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (3 ^ 5) 3]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      root := ⟨r,hrP,hr3,hr21⟩
      hm := hm }
  refine ⟨P,C,fun x hx => ?_,by decide,fun y hy => ?_,fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end CoreHighSearch

namespace CoreHighSearch

def windowCertificate (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  search holes 100000 X Y N (opens X) (succProd X) X.prod (cands X N)

theorem ofCertificate {m N : ℕ} {P : Finset ℕ} {X Y : List ℕ}
    {holes : List (List ℕ × List ℕ × ℕ)} (C : Ctx P m)
    (hc : windowCertificate holes X Y N = true) (hN : 1 ≤ N)
    (hh : ∀ A B k, (A,B,k) ∈ holes → St P A B k → False) : St P X Y N → False :=
  chunk_sound C holes hh 100000 X Y N hN hc

def hL0 := [13,11,7,5,61,31]
def hL1 := [101,67,47,43,23,3]
def hL2 := [127,103,71,47,17,3]
def hL3 := [137,71,47,43,17,3]
def hL4 := [137,73,71,47,17,3]
def hL5 := [137,131,73,43,17,3]
def hL6 := [137,131,103,43,17,3]
def hL7 := [191,137,113,37,17,3]
def hL8 := [17] ++ hL0
def hL9 := [19] ++ hL0
def hL10 := [127] ++ hL1
def hL11 := [137] ++ hL2
def hL12 := [191] ++ hL3
def hL13 := [191] ++ hL4
def hL14 := [191] ++ hL5
def hL15 := [191] ++ hL6
def hL16 := [257] ++ hL7
def hL17 := [19] ++ hL8
def hL18 := [23] ++ hL9
def hL19 := [131] ++ hL10
def hL20 := [191] ++ hL11
def hL21 := [257] ++ hL13
def hL22 := [263] ++ hL14
def hL23 := [263] ++ hL15
def hL24 := [281] ++ hL16
def hL25 := [383] ++ hL12
def hL26 := [37] ++ hL17
def hL27 := [37] ++ hL18
def hL28 := [43] ++ hL17
def hL29 := [43] ++ hL18
def hL30 := [191] ++ hL19
def hL31 := [233] ++ hL20
def hL32 := [281] ++ hL22
def hL33 := [281] ++ hL23
def hL34 := [367] ++ hL21
def hL35 := [367] ++ hL24
def hL36 := [383] ++ hL21
def hL37 := [617] ++ hL25
def hL38 := [43] ++ hL27
def hL39 := [47] ++ hL27
def hL40 := [47] ++ hL29
def hL41 := [67] ++ hL28
def hL42 := [73] ++ hL26
def hL43 := [73] ++ hL27
def hL44 := [257] ++ hL31
def hL45 := [263] ++ hL30
def hL46 := [311] ++ hL33
def hL47 := [383] ++ hL32
def hL48 := [383] ++ hL34
def hL49 := [383] ++ hL35
def hL50 := [443] ++ hL34
def hL51 := [443] ++ hL36
def hL52 := [733] ++ hL37
def hL53 := [73] ++ hL38
def hL54 := [73] ++ hL39
def hL55 := [103] ++ hL38
def hL56 := [103] ++ hL39
def hL57 := [103] ++ hL40
def hL58 := [103] ++ hL41
def hL59 := [103] ++ hL42
def hL60 := [103] ++ hL43
def hL61 := [311] ++ hL44
def hL62 := [367] ++ hL46
def hL63 := [383] ++ hL45
def hL64 := [443] ++ hL47
def hL65 := [443] ++ hL48
def hL66 := [563] ++ hL49
def hL67 := [617] ++ hL50
def hL68 := [617] ++ hL51
def hL69 := [761] ++ hL52
def hL70 := [127] ++ hL54
def hL71 := [127] ++ hL55
def hL72 := [127] ++ hL56
def hL73 := [127] ++ hL57
def hL74 := [127] ++ hL60
def hL75 := [271] ++ hL59
def hL76 := [367] ++ hL53
def hL77 := [383] ++ hL62
def hL78 := [563] ++ hL64
def hL79 := [617] ++ hL63
def hL80 := [617] ++ hL65
def hL81 := [617] ++ hL66
def hL82 := [733] ++ hL61
def hL83 := [733] ++ hL68
def hL84 := [761] ++ hL65
def hL85 := [761] ++ hL67
def hL86 := [823] ++ hL69
def hL87 := [1031] ++ hL61
def hL88 := [131] ++ hL74
def hL89 := [151] ++ hL73
def hL90 := [367] ++ hL71
def hL91 := [367] ++ hL72
def hL92 := [383] ++ hL71
def hL93 := [383] ++ hL76
def hL94 := [541] ++ hL75
def hL95 := [563] ++ hL77
def hL96 := [617] ++ hL71
def hL97 := [617] ++ hL78
def hL98 := [751] ++ hL81
def hL99 := [761] ++ hL80
def hL100 := [761] ++ hL81
def hL101 := [761] ++ hL83
def hL102 := [823] ++ hL71
def hL103 := [823] ++ hL79
def hL104 := [823] ++ hL85
def hL105 := [887] ++ hL84
def hL106 := [1031] ++ hL82
def hL107 := [1117] ++ hL87
def hL108 := [1471] ++ hL70
def hL109 := [1523] ++ hL86
def hL110 := [367] ++ hL88
def hL111 := [571] ++ hL95
def hL112 := [733] ++ hL93
def hL113 := [733] ++ hL97
def hL114 := [751] ++ hL89
def hL115 := [751] ++ hL91
def hL116 := [761] ++ hL98
def hL117 := [773] ++ hL99
def hL118 := [773] ++ hL101
def hL119 := [823] ++ hL89
def hL120 := [823] ++ hL100
def hL121 := [887] ++ hL104
def hL122 := [1031] ++ hL105
def hL123 := [1117] ++ hL106
def hL124 := [1471] ++ hL96
def hL125 := [1531] ++ hL93
def hL126 := [1531] ++ hL107
def hL127 := [2111] ++ hL103
def hL128 := [3137] ++ hL109
def hL129 := [5503] ++ hL90
def hL130 := [5503] ++ hL92
def hL131 := [6143] ++ hL90
def hL132 := [7103] ++ hL90
def hL133 := [7621] ++ hL90
def hL134 := [8191] ++ hL90
def hL135 := [8191] ++ hL92
def hL136 := [8191] ++ hL94
def hL137 := [8191] ++ hL108
def hL138 := [523] ++ hL110
def hL139 := [751] ++ hL111
def hL140 := [761] ++ hL113
def hL141 := [823] ++ hL118
def hL142 := [827] ++ hL117
def hL143 := [1031] ++ hL116
def hL144 := [1031] ++ hL120
def hL145 := [1031] ++ hL121
def hL146 := [1103] ++ hL122
def hL147 := [1663] ++ hL123
def hL148 := [1663] ++ hL126
def hL149 := [2467] ++ hL124
def hL150 := [3061] ++ hL125
def hL151 := [4327] ++ hL127
def hL152 := [4831] ++ hL114
def hL153 := [4943] ++ hL128
def hL154 := [8191] ++ hL112
def hL155 := [8191] ++ hL129
def hL156 := [8191] ++ hL130
def hL157 := [8191] ++ hL131
def hL158 := [8191] ++ hL132
def hL159 := [8191] ++ hL133
def hL160 := [8807] ++ hL134
def hL161 := [9151] ++ hL137
def hL162 := [9397] ++ hL134
def hL163 := [9397] ++ hL135
def hL164 := [11743] ++ hL134
def hL165 := [131071] ++ hL136
def hL166 := [761] ++ hL139
def hL167 := [823] ++ hL140
def hL168 := [887] ++ hL141
def hL169 := [887] ++ hL142
def hL170 := [1103] ++ hL143
def hL171 := [1103] ++ hL144
def hL172 := [1103] ++ hL145
def hL173 := [1523] ++ hL146
def hL174 := [2063] ++ hL147
def hL175 := [2063] ++ hL148
def hL176 := [4817] ++ hL151
def hL177 := [4933] ++ hL149
def hL178 := [5503] ++ hL150
def hL179 := [5503] ++ hL152
def hL180 := [6121] ++ hL150
def hL181 := [6143] ++ hL153
def hL182 := [8191] ++ hL138
def hL183 := [9343] ++ hL154
def hL184 := [9397] ++ hL156
def hL185 := [13183] ++ hL156
def hL186 := [13183] ++ hL164
def hL187 := [16381] ++ hL156
def hL188 := [16381] ++ hL159
def hL189 := [16381] ++ hL164
def hL190 := [18793] ++ hL162
def hL191 := [28411] ++ hL158
def hL192 := [37591] ++ hL157
def hL193 := [131071] ++ hL155
def hL194 := [857] ++ hL166
def hL195 := [887] ++ hL167
def hL196 := [1031] ++ hL168
def hL197 := [1471] ++ hL171
def hL198 := [1471] ++ hL172
def hL199 := [2063] ++ hL173
def hL200 := [2297] ++ hL175
def hL201 := [4127] ++ hL174
def hL202 := [4943] ++ hL176
def hL203 := [6121] ++ hL178
def hL204 := [8191] ++ hL177
def hL205 := [8807] ++ hL181
def hL206 := [26161] ++ hL187
def hL207 := [37591] ++ hL185
def hL208 := [37591] ++ hL189
def hL209 := [131071] ++ hL192
def hL210 := [210943] ++ hL193
def hL211 := [262111] ++ hL193
def hL212 := [1033] ++ hL194
def hL213 := [1151] ++ hL196
def hL214 := [1523] ++ hL195
def hL215 := [1523] ++ hL197
def hL216 := [1523] ++ hL198
def hL217 := [3181] ++ hL199
def hL218 := [4127] ++ hL200
def hL219 := [5503] ++ hL201
def hL220 := [5693] ++ hL201
def hL221 := [6143] ++ hL202
def hL222 := [8191] ++ hL203
def hL223 := [9343] ++ hL205
def hL224 := [52321] ++ hL206
def hL225 := [75181] ++ hL207
def hL226 := [131071] ++ hL204
def hL227 := [524287] ++ hL209
def hL228 := [1103] ++ hL212
def hL229 := [1523] ++ hL213
def hL230 := [1531] ++ hL216
def hL231 := [1811] ++ hL215
def hL232 := [4127] ++ hL217
def hL233 := [4397] ++ hL218
def hL234 := [5693] ++ hL219
def hL235 := [6143] ++ hL220
def hL236 := [6491] ++ hL221
def hL237 := [9887] ++ hL223
def hL238 := [131071] ++ hL224
def hL239 := [262111] ++ hL226
def hL240 := [1471] ++ hL228
def hL241 := [1523] ++ hL228
def hL242 := [2063] ++ hL229
def hL243 := [2063] ++ hL230
def hL244 := [2063] ++ hL231
def hL245 := [5503] ++ hL232
def hL246 := [5503] ++ hL233
def hL247 := [6143] ++ hL234
def hL248 := [7591] ++ hL235
def hL249 := [8447] ++ hL236
def hL250 := [11743] ++ hL237
def hL251 := [1523] ++ hL240
def hL252 := [1663] ++ hL241
def hL253 := [2207] ++ hL243
def hL254 := [2207] ++ hL244
def hL255 := [2663] ++ hL242
def hL256 := [5693] ++ hL246
def hL257 := [6143] ++ hL245
def hL258 := [6277] ++ hL247
def hL259 := [8807] ++ hL248
def hL260 := [9343] ++ hL249
def hL261 := [13183] ++ hL250
def hL262 := [2111] ++ hL252
def hL263 := [2297] ++ hL253
def hL264 := [3181] ++ hL255
def hL265 := [3623] ++ hL254
def hL266 := [6143] ++ hL256
def hL267 := [7103] ++ hL257
def hL268 := [9343] ++ hL259
def hL269 := [9887] ++ hL260
def hL270 := [16381] ++ hL261
def hL271 := [2287] ++ hL262
def hL272 := [3181] ++ hL263
def hL273 := [4127] ++ hL264
def hL274 := [4127] ++ hL265
def hL275 := [6277] ++ hL266
def hL276 := [9397] ++ hL267
def hL277 := [12983] ++ hL269
def hL278 := [3301] ++ hL271
def hL279 := [4127] ++ hL272
def hL280 := [4943] ++ hL273
def hL281 := [4943] ++ hL274
def hL282 := [7591] ++ hL275
def hL283 := [13183] ++ hL277
def hL284 := [14207] ++ hL276
def hL285 := [4817] ++ hL278
def hL286 := [4943] ++ hL279
def hL287 := [5503] ++ hL280
def hL288 := [6143] ++ hL280
def hL289 := [16381] ++ hL282
def hL290 := [16381] ++ hL283
def hL291 := [16381] ++ hL284
def hL292 := [5503] ++ hL286
def hL293 := [5693] ++ hL285
def hL294 := [6143] ++ hL286
def hL295 := [6143] ++ hL287
def hL296 := [7103] ++ hL287
def hL297 := [7103] ++ hL288
def hL298 := [18127] ++ hL290
def hL299 := [29873] ++ hL289
def hL300 := [33023] ++ hL291
def hL301 := [6143] ++ hL292
def hL302 := [6143] ++ hL293
def hL303 := [7103] ++ hL294
def hL304 := [7103] ++ hL295
def hL305 := [7621] ++ hL296
def hL306 := [7621] ++ hL297
def hL307 := [8807] ++ hL295
def hL308 := [27191] ++ hL298
def hL309 := [33023] ++ hL299
def hL310 := [37591] ++ hL300
def hL311 := [6203] ++ hL302
def hL312 := [7103] ++ hL301
def hL313 := [7621] ++ hL303
def hL314 := [7621] ++ hL304
def hL315 := [8191] ++ hL305
def hL316 := [8807] ++ hL304
def hL317 := [8807] ++ hL305
def hL318 := [8807] ++ hL306
def hL319 := [9887] ++ hL307
def hL320 := [28031] ++ hL308
def hL321 := [36767] ++ hL309
def hL322 := [38183] ++ hL310
def hL323 := [6863] ++ hL311
def hL324 := [7621] ++ hL312
def hL325 := [8807] ++ hL314
def hL326 := [8807] ++ hL315
def hL327 := [8831] ++ hL313
def hL328 := [9397] ++ hL314
def hL329 := [9397] ++ hL317
def hL330 := [9397] ++ hL318
def hL331 := [11743] ++ hL316
def hL332 := [11743] ++ hL319
def hL333 := [33791] ++ hL320
def hL334 := [48767] ++ hL322
def hL335 := [57173] ++ hL321
def hL336 := [7331] ++ hL323
def hL337 := [8831] ++ hL324
def hL338 := [9397] ++ hL325
def hL339 := [9397] ++ hL326
def hL340 := [9397] ++ hL327
def hL341 := [9887] ++ hL325
def hL342 := [9887] ++ hL327
def hL343 := [9887] ++ hL328
def hL344 := [9887] ++ hL329
def hL345 := [9887] ++ hL330
def hL346 := [13183] ++ hL332
def hL347 := [15241] ++ hL331
def hL348 := [38543] ++ hL333
def hL349 := [59747] ++ hL335
def hL350 := [66047] ++ hL334
def hL351 := [7591] ++ hL336
def hL352 := [9887] ++ hL337
def hL353 := [9887] ++ hL338
def hL354 := [9887] ++ hL339
def hL355 := [9887] ++ hL340
def hL356 := [11743] ++ hL341
def hL357 := [11743] ++ hL344
def hL358 := [11743] ++ hL345
def hL359 := [13183] ++ hL342
def hL360 := [16381] ++ hL346
def hL361 := [18287] ++ hL347
def hL362 := [39551] ++ hL348
def hL363 := [66047] ++ hL349
def hL364 := [70607] ++ hL350
def hL365 := [8447] ++ hL351
def hL366 := [10211] ++ hL355
def hL367 := [11743] ++ hL353
def hL368 := [11867] ++ hL352
def hL369 := [13183] ++ hL353
def hL370 := [13183] ++ hL356
def hL371 := [13183] ++ hL357
def hL372 := [13183] ++ hL358
def hL373 := [14207] ++ hL353
def hL374 := [16381] ++ hL359
def hL375 := [24767] ++ hL361
def hL376 := [26161] ++ hL360
def hL377 := [69247] ++ hL362
def hL378 := [71551] ++ hL363
def hL379 := [76367] ++ hL364
def hL380 := [9343] ++ hL365
def hL381 := [13183] ++ hL366
def hL382 := [14207] ++ hL366
def hL383 := [14207] ++ hL369
def hL384 := [14207] ++ hL371
def hL385 := [14207] ++ hL372
def hL386 := [14831] ++ hL370
def hL387 := [16381] ++ hL373
def hL388 := [18793] ++ hL374
def hL389 := [26423] ++ hL375
def hL390 := [26573] ++ hL376
def hL391 := [71411] ++ hL377
def hL392 := [131063] ++ hL379
def hL393 := [13723] ++ hL380
def hL394 := [14207] ++ hL381
def hL395 := [14831] ++ hL383
def hL396 := [14831] ++ hL385
def hL397 := [16381] ++ hL382
def hL398 := [16381] ++ hL384
def hL399 := [16381] ++ hL386
def hL400 := [18287] ++ hL387
def hL401 := [33023] ++ hL389
def hL402 := [33023] ++ hL390
def hL403 := [35327] ++ hL388
def hL404 := [79103] ++ hL391
def hL405 := [195071] ++ hL392
def hL406 := [16381] ++ hL396
def hL407 := [18287] ++ hL395
def hL408 := [24571] ++ hL398
def hL409 := [24767] ++ hL399
def hL410 := [24767] ++ hL400
def hL411 := [35051] ++ hL397
def hL412 := [35327] ++ hL394
def hL413 := [36767] ++ hL403
def hL414 := [39551] ++ hL402
def hL415 := [48767] ++ hL401
def hL416 := [90227] ++ hL404
def hL417 := [196583] ++ hL405
def hL418 := [18287] ++ hL406
def hL419 := [24767] ++ hL407
def hL420 := [26161] ++ hL408
def hL421 := [26423] ++ hL409
def hL422 := [33023] ++ hL410
def hL423 := [35327] ++ hL411
def hL424 := [36767] ++ hL412
def hL425 := [39551] ++ hL413
def hL426 := [48767] ++ hL414
def hL427 := [66047] ++ hL415
def hL428 := [236783] ++ hL417
def hL429 := [26161] ++ hL418
def hL430 := [26161] ++ hL419
def hL431 := [26573] ++ hL420
def hL432 := [26573] ++ hL421
def hL433 := [36767] ++ hL423
def hL434 := [40847] ++ hL424
def hL435 := [53147] ++ hL426
def hL436 := [73727] ++ hL427
def hL437 := [79103] ++ hL425
def hL438 := [262127] ++ hL428
def hL439 := [26423] ++ hL429
def hL440 := [26573] ++ hL430
def hL441 := [29663] ++ hL432
def hL442 := [33023] ++ hL431
def hL443 := [94207] ++ hL433
def hL444 := [94207] ++ hL434
def hL445 := [98297] ++ hL436
def hL446 := [305471] ++ hL438
def hL447 := [29663] ++ hL439
def hL448 := [29663] ++ hL440
def hL449 := [33023] ++ hL441
def hL450 := [36857] ++ hL442
def hL451 := [98047] ++ hL444
def hL452 := [131063] ++ hL445
def hL453 := [326561] ++ hL446
def hL454 := [33023] ++ hL448
def hL455 := [37591] ++ hL447
def hL456 := [39551] ++ hL450
def hL457 := [132071] ++ hL451
def hL458 := [404113] ++ hL453
def hL459 := [39551] ++ hL454
def hL460 := [39551] ++ hL455
def hL461 := [53147] ++ hL456
def hL462 := [141311] ++ hL457
def hL463 := [451103] ++ hL458
def hL464 := [48767] ++ hL460
def hL465 := [53147] ++ hL459
def hL466 := [66047] ++ hL461
def hL467 := [66047] ++ hL465
def hL468 := [68597] ++ hL464
def hL469 := [75181] ++ hL466
def hL470 := [73727] ++ hL468
def hL471 := [79103] ++ hL469
def hL472 := [79103] ++ hL470
def hL473 := [196583] ++ hL471
def hL474 := [85247] ++ hL472
def hL475 := [210943] ++ hL473
def hL476 := [91463] ++ hL474
def hL477 := [262111] ++ hL475
def hL478 := [99053] ++ hL476
def hL479 := [504991] ++ hL477
def hL480 := [108631] ++ hL478
def hL481 := [528383] ++ hL479
def hL482 := [121951] ++ hL480
def hL483 := [566911] ++ hL481
def hL484 := [132071] ++ hL482
def hL485 := [757487] ++ hL483
def hL486 := [156971] ++ hL484
def hL487 := [786431] ++ hL485
def hL488 := [162947] ++ hL486
def hL489 := [907223] ++ hL487
def hL490 := [182927] ++ hL488
def hL491 := [195071] ++ hL490
def hL492 := [196583] ++ hL491
def hL493 := [210943] ++ hL492
def hL494 := [262111] ++ hL492
def hL495 := [294911] ++ hL493
def hL496 := [294911] ++ hL494
def hL497 := [372871] ++ hL495
def hL498 := [372871] ++ hL496
def hL499 := [407221] ++ hL497
def hL500 := [451103] ++ hL499

variable {m : ℕ} {P : Finset ℕ}

def x0 := [69247,8191,3847,541,271,43] ++ hL26
def y0 := [66047,33023,23081,16381,12983,6491,6143,5503,4327,4127,3181,2063,1663,1117,1031,887,443,383,311,257,191,127,103,101,73,67,47,23,3]
set_option maxHeartbeats 0 in
theorem c0 : windowCertificate [] x0 y0 69247 = true := by
  decide +kernel
theorem d0 (C : Ctx P m) : St P x0 y0 69247 → False := by
  apply ofCertificate C c0 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x1 := [4327,541,271,43] ++ hL26
def y1 := [4127,3847,3181,2063,1663,1117,1031,887,443,383,311,257,191,127,103,101,73,67,47,23,3]
set_option maxHeartbeats 0 in
theorem c1 : windowCertificate [] x1 y1 4327 = true := by
  decide +kernel
theorem d1 (C : Ctx P m) : St P x1 y1 4327 → False := by
  apply ofCertificate C c1 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x2 := [30781,15391,8191,5503,541,271,43] ++ hL26
def y2 := [16381,14207,12983,7103,6491,6143,4327,4127,3847,3181,2063,1663,1117,1031,887,443,383,311,257,191,127,103,101,73,67,47,23,3]
set_option maxHeartbeats 0 in
theorem c2 : windowCertificate [] x2 y2 61561 = true := by
  decide +kernel
theorem d2 (C : Ctx P m) : St P x2 y2 61561 → False := by
  apply ofCertificate C c2 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x3 := [8191,5503,541,271,43] ++ hL26
def y3 := [14207,12983,7103,6491,6143,4327,4127,3847,3181,2063,1663,1117,1031,887,443,383,311,257,191,127,103,101,73,67,47,23,3]
set_option maxHeartbeats 0 in
theorem c3 : windowCertificate [(x2, y2, 61561)] x3 y3 8191 = true := by
  decide +kernel
theorem d3 (C : Ctx P m) : St P x3 y3 8191 → False := by
  apply ofCertificate C c3 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d2 C

def x4 := [43] ++ hL26
def y4 := [23,3]
set_option maxHeartbeats 0 in
theorem c4 : windowCertificate [(x0, y0, 69247), (x1, y1, 4327), (x3, y3, 8191)] x4 y4 43 = true := by
  decide +kernel
theorem d4 (C : Ctx P m) : St P x4 y4 43 → False := by
  apply ofCertificate C c4 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d0 C
  · exact d1 C
  · exact d3 C

def x5 := [73,67] ++ hL26
def y5 := [6863,6143,5693,4817,4421,2287,2143,2111,1741,1663,1607,857,571,401,383,311,263,191,131,127,103,47,43,23,3]
set_option maxHeartbeats 0 in
theorem c5 : windowCertificate [] x5 y5 4609 = true := by
  decide +kernel
theorem d5 (C : Ctx P m) : St P x5 y5 4609 → False := by
  apply ofCertificate C c5 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x6 := [524287,69247] ++ hL136
def y6 := [786431,616703,290047,262111,240607,210943,196583,149503,138493,131071,90227,79103] ++ hL362
set_option maxHeartbeats 0 in
theorem c6 : windowCertificate [] x6 y6 524287 = true := by
  decide +kernel
theorem d6 (C : Ctx P m) : St P x6 y6 524287 → False := by
  apply ofCertificate C c6 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x7 := [149503] ++ hL165
def y7 := [262111,210943,207743,196583] ++ hL416
set_option maxHeartbeats 0 in
theorem c7 : windowCertificate [] x7 y7 149503 = true := by
  decide +kernel
theorem d7 (C : Ctx P m) : St P x7 y7 149503 → False := by
  apply ofCertificate C c7 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x8 := [33554167,4194271,1048573,524287,262111,210943] ++ hL165
def y8 := [912961303,805300007,738197503,667273727,612366631,492762847,459218471,315752447,222755807,201325001,157876223,138412031,111212287,106364927,100650623,73125887,52625407,46137211,38273023,37125967,30797677,27803071,20852303,19734527,9281491,6291437,4933631,4570367,4431871,3289087,1737691,1265657,786431,616703,524221,207743,196583,149503] ++ hL416
set_option maxHeartbeats 0 in
theorem c8 : windowCertificate [] x8 y8 1073733313 = true := by
  decide +kernel
theorem d8 (C : Ctx P m) : St P x8 y8 1073733313 → False := by
  apply ofCertificate C c8 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x9 := [33554167,4194271,1048573,524287,262111,210943] ++ hL165
def y9 := [667273727,612366631,492762847,459218471,315752447,222755807,201325001,157876223,138412031,111212287,106364927,100650623,73125887,52625407,46137211,38273023,37125967,30797677,27803071,20852303,19734527,9281491,6291437,4933631,4570367,4431871,3289087,1737691,1265657,786431,616703,524221,207743,196583,149503] ++ hL416
set_option maxHeartbeats 0 in
theorem c9 : windowCertificate [(x8, y8, 1073733313)] x9 y9 536866657 = true := by
  decide +kernel
theorem d9 (C : Ctx P m) : St P x9 y9 536866657 → False := by
  apply ofCertificate C c9 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d8 C

def x10 := [4431871,1048573,524287,262111,210943] ++ hL165
def y10 := [37125967,30797677,19734527,9281491,6291437,4933631,4194271,3289087,1737691,1265657,786431,616703,524221,207743,196583,149503] ++ hL416
set_option maxHeartbeats 0 in
theorem c10 : windowCertificate [] x10 y10 35454961 = true := by
  decide +kernel
theorem d10 (C : Ctx P m) : St P x10 y10 35454961 → False := by
  apply ofCertificate C c10 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x11 := [1048573,524287,262111,210943] ++ hL165
def y11 := [3289087,1737691,1265657,786431,616703,524221,207743,196583,149503] ++ hL416
set_option maxHeartbeats 0 in
theorem c11 : windowCertificate [(x9, y9, 536866657), (x10, y10, 35454961)] x11 y11 2097145 = true := by
  decide +kernel
theorem d11 (C : Ctx P m) : St P x11 y11 2097145 → False := by
  apply ofCertificate C c11 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d9 C
  · exact d10 C

def x12 := [262111] ++ hL165
def y12 := [240607,210943,207743,196583,149503] ++ hL416
set_option maxHeartbeats 0 in
theorem c12 : windowCertificate [] x12 y12 262111 = true := by
  decide +kernel
theorem d12 (C : Ctx P m) : St P x12 y12 262111 → False := by
  apply ofCertificate C c12 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x13 := hL165
def y13 := [210943,207743,196583,149503] ++ hL416
set_option maxHeartbeats 0 in
theorem c13 : windowCertificate [(x12, y12, 262111)] x13 y13 131071 = true := by
  decide +kernel
theorem d13 (C : Ctx P m) : St P x13 y13 131071 → False := by
  apply ofCertificate C c13 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d12 C

def x14 := hL165
def y14 := hL416
set_option maxHeartbeats 0 in
theorem c14 : windowCertificate [(x7, y7, 149503), (x11, y11, 2097145), (x13, y13, 131071)] x14 y14 131071 = true := by
  decide +kernel
theorem d14 (C : Ctx P m) : St P x14 y14 131071 → False := by
  apply ofCertificate C c14 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d7 C
  · exact d11 C
  · exact d13 C

def x15 := hL136
def y15 := [131071] ++ hL416
set_option maxHeartbeats 0 in
theorem c15 : windowCertificate [] x15 y15 131041 = true := by
  decide +kernel
theorem d15 (C : Ctx P m) : St P x15 y15 131041 → False := by
  apply ofCertificate C c15 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x16 := hL94
def y16 := [8447,8191] ++ hL236
set_option maxHeartbeats 0 in
theorem c16 : windowCertificate [] x16 y16 8641 = true := by
  decide +kernel
theorem d16 (C : Ctx P m) : St P x16 y16 8641 → False := by
  apply ofCertificate C c16 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x17 := hL59
def y17 := hL45
set_option maxHeartbeats 0 in
theorem c17 : windowCertificate [(x6, y6, 524287), (x14, y14, 131071), (x15, y15, 131041), (x16, y16, 8641)] x17 y17 205 = true := by
  decide +kernel
theorem d17 (C : Ctx P m) : St P x17 y17 205 → False := by
  apply ofCertificate C c17 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d6 C
  · exact d14 C
  · exact d15 C
  · exact d16 C

def x18 := [69247,16381,8191,571,541,271,127] ++ hL42
def y18 := [74167,48767,28031,27407,18541,12983,9343,6491,6143,4567,4327,1523,761,383,311,263,191,131,103] ++ hL1
set_option maxHeartbeats 0 in
theorem c18 : windowCertificate [] x18 y18 69247 = true := by
  decide +kernel
theorem d18 (C : Ctx P m) : St P x18 y18 69247 → False := by
  apply ofCertificate C c18 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x19 := [16381,8191,571,541,271,127] ++ hL42
def y19 := [69247,48767,28031,27407,18541,12983,9343,6491,6143,4567,4327,1523,761,383,311,263,191,131,103] ++ hL1
set_option maxHeartbeats 0 in
theorem c19 : windowCertificate [] x19 y19 65521 = true := by
  decide +kernel
theorem d19 (C : Ctx P m) : St P x19 y19 65521 → False := by
  apply ofCertificate C c19 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x20 := [138493,131071,69247,18541,8191,571,541,271,127] ++ hL42
def y20 := [262111,196583,27407,16381,12983,9343,6491,6143,4567,4327,1523,761,383,311,263,191,131,103] ++ hL1
set_option maxHeartbeats 0 in
theorem c20 : windowCertificate [] x20 y20 276985 = true := by
  decide +kernel
theorem d20 (C : Ctx P m) : St P x20 y20 276985 → False := by
  apply ofCertificate C c20 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x21 := [524221,292351,262111,131071,69247,18541,8191,571,541,271,127] ++ hL42
def y21 := [196583,138493,27407,16381,12983,9343,6491,6143,4567,4327,1523,761,383,311,263,191,131,103] ++ hL1
set_option maxHeartbeats 0 in
theorem c21 : windowCertificate [] x21 y21 524221 = true := by
  decide +kernel
theorem d21 (C : Ctx P m) : St P x21 y21 524221 → False := by
  apply ofCertificate C c21 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x22 := [131071,69247,18541,8191,571,541,271,127] ++ hL42
def y22 := [27407,16381,12983,9343,6491,6143,4567,4327,1523,761,383,311,263,191,131,103] ++ hL1
set_option maxHeartbeats 0 in
theorem c22 : windowCertificate [(x20, y20, 276985), (x21, y21, 524221)] x22 y22 131071 = true := by
  decide +kernel
theorem d22 (C : Ctx P m) : St P x22 y22 131071 → False := by
  apply ofCertificate C c22 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d20 C
  · exact d21 C

def x23 := [8191,571,541,271,127] ++ hL42
def y23 := [16381,12983,9343,6491,6143,4567,4327,1523,761,383,311,263,191,131,103] ++ hL1
set_option maxHeartbeats 0 in
theorem c23 : windowCertificate [(x22, y22, 131071)] x23 y23 16381 = true := by
  decide +kernel
theorem d23 (C : Ctx P m) : St P x23 y23 16381 → False := by
  apply ofCertificate C c23 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d22 C

def x24 := hL26
def y24 := [67,47,43,23,3]
set_option maxHeartbeats 0 in
theorem c24 : windowCertificate [(x17, y17, 205), (x18, y18, 69247), (x19, y19, 65521), (x23, y23, 16381)] x24 y24 73 = true := by
  decide +kernel
theorem d24 (C : Ctx P m) : St P x24 y24 73 → False := by
  apply ofCertificate C c24 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d17 C
  · exact d18 C
  · exact d19 C
  · exact d23 C

def x25 := [524287,131071,34303,13183,5503,127] ++ hL58
def y25 := [823271,786431,780287,500953,316391,274423,205817,195071,132071,115823,58367,48767,14591,9887,8191,6143,4943,4127,2143,2063,1823,1607,1523,1031,911,823,761,617,607,401,383,257,227,191,151,113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c25 : windowCertificate [] x25 y25 1048573 = true := by
  decide +kernel
theorem d25 (C : Ctx P m) : St P x25 y25 1048573 → False := by
  apply ofCertificate C c25 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x26 := [13183,5503,127] ++ hL58
def y26 := [14591,9887,8191,6143,4943,4127,2143,2063,1823,1607,1523,1031,911,823,761,617,607,401,383,257,227,191,151,113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c26 : windowCertificate [(x25, y25, 1048573)] x26 y26 26365 = true := by
  decide +kernel
theorem d26 (C : Ctx P m) : St P x26 y26 26365 → False := by
  apply ofCertificate C c26 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d25 C

def x27 := [274423,34303,16381,13183,8191,127] ++ hL58
def y27 := [418303,393143,316391,313727,262127,207517,205817,195071,131071,131063,115823,66047,58367,48767,33023,14591,9887,9803,6143,5503,4943,4127,2143,2063,1823,1607,1523,1031,911,823,761,617,607,401,383,257,227,191,151,113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c27 : windowCertificate [] x27 y27 274423 = true := by
  decide +kernel
theorem d27 (C : Ctx P m) : St P x27 y27 274423 → False := by
  apply ofCertificate C c27 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x28 := [34303,16381,13183,8191,127] ++ hL58
def y28 := [131063,115823,66047,58367,48767,33023,14591,9887,9803,6143,5503,4943,4127,2143,2063,1823,1607,1523,1031,911,823,761,617,607,401,383,257,227,191,151,113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c28 : windowCertificate [(x27, y27, 274423)] x28 y28 68605 = true := by
  decide +kernel
theorem d28 (C : Ctx P m) : St P x28 y28 68605 → False := by
  apply ofCertificate C c28 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d27 C

def x29 := [8191,127] ++ hL58
def y29 := [9887,9803,6143,5503,4943,4127,2143,2063,1823,1607,1523,1031,911,823,761,617,607,401,383,257,227,191,151,113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c29 : windowCertificate [(x28, y28, 68605)] x29 y29 8191 = true := by
  decide +kernel
theorem d29 (C : Ctx P m) : St P x29 y29 8191 → False := by
  apply ofCertificate C c29 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d28 C

def x30 := [110281,8191,5503,823,151] ++ hL58
def y30 := [102911,39503,34303,20233,19751,16381,7247,6143,4937,4831,4127,3623,2143,2063,1811,1607,1031,617,401,383,257,191,127,113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c30 : windowCertificate [] x30 y30 110281 = true := by
  decide +kernel
theorem d30 (C : Ctx P m) : St P x30 y30 110281 → False := by
  apply ofCertificate C c30 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x31 := [823,151] ++ hL58
def y31 := [4127,3623,2143,2063,1811,1607,1031,617,401,383,257,191,127,113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c31 : windowCertificate [(x30, y30, 110281)] x31 y31 3289 = true := by
  decide +kernel
theorem d31 (C : Ctx P m) : St P x31 y31 3289 → False := by
  apply ofCertificate C c31 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d30 C

def x32 := hL58
def y32 := [113,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c32 : windowCertificate [(x26, y26, 26365), (x29, y29, 8191), (x31, y31, 3289)] x32 y32 103 = true := by
  decide +kernel
theorem d32 (C : Ctx P m) : St P x32 y32 103 → False := by
  apply ofCertificate C c32 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d26 C
  · exact d29 C
  · exact d31 C

def x33 := hL28
def y33 := [101,67,47,37,23,3]
set_option maxHeartbeats 0 in
theorem c33 : windowCertificate [] x33 y33 85 = true := by
  decide +kernel
theorem d33 (C : Ctx P m) : St P x33 y33 85 → False := by
  apply ofCertificate C c33 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x34 := hL17
def y34 := [23,3]
set_option maxHeartbeats 0 in
theorem c34 : windowCertificate [(x4, y4, 43), (x5, y5, 4609), (x24, y24, 73), (x32, y32, 103), (x33, y33, 85)] x34 y34 37 = true := by
  decide +kernel
theorem d34 (C : Ctx P m) : St P x34 y34 37 → False := by
  apply ofCertificate C c34 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d4 C
  · exact d5 C
  · exact d24 C
  · exact d32 C
  · exact d33 C

def x35 := [524221,262111,149503,131071,8191,1471,1117,191] ++ hL53
def y35 := [214463,196583,70607,36671,28031,16381,9343,6701,6143,4583,1103,1031,383,367,311,257] ++ hL11
set_option maxHeartbeats 0 in
theorem c35 : windowCertificate [] x35 y35 524221 = true := by
  decide +kernel
theorem d35 (C : Ctx P m) : St P x35 y35 524221 → False := by
  apply ofCertificate C c35 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x36 := [131071,8191,1471,1117,191] ++ hL53
def y36 := [70607,36671,28031,16381,9343,6701,6143,4583,1103,1031,383,367,311,257] ++ hL11
set_option maxHeartbeats 0 in
theorem c36 : windowCertificate [(x35, y35, 524221)] x36 y36 131071 = true := by
  decide +kernel
theorem d36 (C : Ctx P m) : St P x36 y36 131071 → False := by
  apply ofCertificate C c36 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d35 C

def x37 := [1471,191] ++ hL53
def y37 := [1117,1103,1031,383,367,311,257] ++ hL11
set_option maxHeartbeats 0 in
theorem c37 : windowCertificate [] x37 y37 1471 = true := by
  decide +kernel
theorem d37 (C : Ctx P m) : St P x37 y37 1471 → False := by
  apply ofCertificate C c37 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x38 := [191] ++ hL53
def y38 := [1103,1031,383,367,311,257] ++ hL11
set_option maxHeartbeats 0 in
theorem c38 : windowCertificate [(x36, y36, 131071), (x37, y37, 1471)] x38 y38 761 = true := by
  decide +kernel
theorem d38 (C : Ctx P m) : St P x38 y38 761 → False := by
  apply ofCertificate C c38 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d36 C
  · exact d37 C

def x39 := [4111,367,257] ++ hL53
def y39 := [9343,8807,8221,8191,7591,6143,5693,3083,1663,733,383,311] ++ hL31
set_option maxHeartbeats 0 in
theorem c39 : windowCertificate [] x39 y39 8221 = true := by
  decide +kernel
theorem d39 (C : Ctx P m) : St P x39 y39 8221 → False := by
  apply ofCertificate C c39 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x40 := [7591,367,257] ++ hL53
def y40 := [6143,5693,4111,3083,1663,733,383,311] ++ hL31
set_option maxHeartbeats 0 in
theorem c40 : windowCertificate [] x40 y40 7591 = true := by
  decide +kernel
theorem d40 (C : Ctx P m) : St P x40 y40 7591 → False := by
  apply ofCertificate C c40 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x41 := [9343,8191,367,257] ++ hL53
def y41 := [11743,8807,7591,6143,5693,4111,3083,1663,733,383,311] ++ hL31
set_option maxHeartbeats 0 in
theorem c41 : windowCertificate [] x41 y41 9343 = true := by
  decide +kernel
theorem d41 (C : Ctx P m) : St P x41 y41 9343 → False := by
  apply ofCertificate C c41 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x42 := [11743,8191,367,257] ++ hL53
def y42 := [9343,8807,7591,6143,5693,4111,3083,1663,733,383,311] ++ hL31
set_option maxHeartbeats 0 in
theorem c42 : windowCertificate [] x42 y42 11743 = true := by
  decide +kernel
theorem d42 (C : Ctx P m) : St P x42 y42 11743 → False := by
  apply ofCertificate C c42 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x43 := [367,257] ++ hL53
def y43 := [7591,6143,5693,4111,3083,1663,733,383,311] ++ hL31
set_option maxHeartbeats 0 in
theorem c43 : windowCertificate [(x41, y41, 9343), (x42, y42, 11743)] x43 y43 5857 = true := by
  decide +kernel
theorem d43 (C : Ctx P m) : St P x43 y43 5857 → False := by
  apply ofCertificate C c43 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d41 C
  · exact d42 C

def x44 := [524287,131071,12553,6277] ++ hL112
def y44 := [955967,914783,786431,602543,562943,238991,98047,76231,59747,57173,36767,29873,8191] ++ hL266
set_option maxHeartbeats 0 in
theorem c44 : windowCertificate [] x44 y44 1048573 = true := by
  decide +kernel
theorem d44 (C : Ctx P m) : St P x44 y44 1048573 → False := by
  apply ofCertificate C c44 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x45 := [76231] ++ hL183
def y45 := [131071,98047] ++ hL378
set_option maxHeartbeats 0 in
theorem c45 : windowCertificate [] x45 y45 152461 = true := by
  decide +kernel
theorem d45 (C : Ctx P m) : St P x45 y45 152461 → False := by
  apply ofCertificate C c45 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x46 := [16777183,4194271,2096893,1048447,524287,131071,98047] ++ hL183
def y46 := [288227327,219807743,219149407,205695487,157342847,134912671,109051903,100663097,93280511,78671423,73269247,62672843,50592251,39335711,33554167,30590663,27475967,24206591,19283951,15295331,12855967,12581357,10196887,9833927,9412511,8454143,7318271,6868991,4820987,4579327,3587711,3145721,2458481,1048573,1008607,914783,896927,858623,851863,819493,803497,786431,562943,528383,262111,252151,196583,76231] ++ hL378
set_option maxHeartbeats 0 in
theorem c46 : windowCertificate [] x46 y46 268434913 = true := by
  decide +kernel
theorem d46 (C : Ctx P m) : St P x46 y46 268434913 → False := by
  apply ofCertificate C c46 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x47 := [4194271,2096893,1048447,524287,131071,98047] ++ hL183
def y47 := [30590663,27475967,24206591,19283951,16777183,15295331,12855967,12581357,10196887,9833927,9412511,8454143,7318271,6868991,4820987,4579327,3587711,3145721,2458481,1048573,1008607,914783,896927,858623,851863,819493,803497,786431,562943,528383,262111,252151,196583,76231] ++ hL378
set_option maxHeartbeats 0 in
theorem c47 : windowCertificate [] x47 y47 33554161 = true := by
  decide +kernel
theorem d47 (C : Ctx P m) : St P x47 y47 33554161 → False := by
  apply ofCertificate C c47 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x48 := [2096893,1048447,524287,131071,98047] ++ hL183
def y48 := [3587711,3145721,2458481,1048573,1008607,914783,896927,858623,851863,819493,803497,786431,562943,528383,262111,252151,196583,76231] ++ hL378
set_option maxHeartbeats 0 in
theorem c48 : windowCertificate [(x46, y46, 268434913), (x47, y47, 33554161)] x48 y48 4193785 = true := by
  decide +kernel
theorem d48 (C : Ctx P m) : St P x48 y48 4193785 → False := by
  apply ofCertificate C c48 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d46 C
  · exact d47 C

def x49 := [524287,131071,98047] ++ hL183
def y49 := [819493,803497,786431,562943,528383,262111,252151,196583,76231] ++ hL378
set_option maxHeartbeats 0 in
theorem c49 : windowCertificate [(x48, y48, 4193785)] x49 y49 524287 = true := by
  decide +kernel
theorem d49 (C : Ctx P m) : St P x49 y49 524287 → False := by
  apply ofCertificate C c49 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d48 C

def x50 := [98047] ++ hL183
def y50 := [76231] ++ hL378
set_option maxHeartbeats 0 in
theorem c50 : windowCertificate [(x49, y49, 524287)] x50 y50 98047 = true := by
  decide +kernel
theorem d50 (C : Ctx P m) : St P x50 y50 98047 → False := by
  apply ofCertificate C c50 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d49 C

def x51 := [131071] ++ hL183
def y51 := [252151,238991,196583,98047,76231] ++ hL378
set_option maxHeartbeats 0 in
theorem c51 : windowCertificate [] x51 y51 131071 = true := by
  decide +kernel
theorem d51 (C : Ctx P m) : St P x51 y51 131071 → False := by
  apply ofCertificate C c51 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x52 := hL183
def y52 := [98047,76231] ++ hL378
set_option maxHeartbeats 0 in
theorem c52 : windowCertificate [(x51, y51, 131071)] x52 y52 74737 = true := by
  decide +kernel
theorem d52 (C : Ctx P m) : St P x52 y52 74737 → False := by
  apply ofCertificate C c52 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d51 C

def x53 := [25100287,131071,50221,25111,16381] ++ hL154
def y53 := [40894151,33548287,27257983,20393983,13631383,10223537,7647743,7318271,5110871,4194271,3823871,1568767,955967,914783,786431,562943,524287,393143,238991,98047,76231,59747,57173,36767,29873,9343] ++ hL282
set_option maxHeartbeats 0 in
theorem c53 : windowCertificate [] x53 y53 50200573 = true := by
  decide +kernel
theorem d53 (C : Ctx P m) : St P x53 y53 50200573 → False := by
  apply ofCertificate C c53 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x54 := [131071,50221,25111,16381] ++ hL154
def y54 := [20393983,13631383,10223537,7647743,7318271,5110871,4194271,3823871,1568767,955967,914783,786431,562943,524287,393143,238991,98047,76231,59747,57173,36767,29873,9343] ++ hL282
set_option maxHeartbeats 0 in
theorem c54 : windowCertificate [(x53, y53, 50200573)] x54 y54 16776961 = true := by
  decide +kernel
theorem d54 (C : Ctx P m) : St P x54 y54 16776961 → False := by
  apply ofCertificate C c54 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d53 C

def x55 := [25111,16381] ++ hL154
def y55 := [36767,29873,9343] ++ hL282
set_option maxHeartbeats 0 in
theorem c55 : windowCertificate [(x54, y54, 16776961)] x55 y55 50221 = true := by
  decide +kernel
theorem d55 (C : Ctx P m) : St P x55 y55 50221 → False := by
  apply ofCertificate C c55 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d54 C

def x56 := [16381] ++ hL154
def y56 := [29873,28031,25111,9343] ++ hL282
set_option maxHeartbeats 0 in
theorem c56 : windowCertificate [] x56 y56 16381 = true := by
  decide +kernel
theorem d56 (C : Ctx P m) : St P x56 y56 16381 → False := by
  apply ofCertificate C c56 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x57 := hL154
def y57 := hL282
set_option maxHeartbeats 0 in
theorem c57 : windowCertificate [(x45, y45, 152461), (x50, y50, 98047), (x52, y52, 74737), (x55, y55, 50221), (x56, y56, 16381)] x57 y57 8191 = true := by
  decide +kernel
theorem d57 (C : Ctx P m) : St P x57 y57 8191 → False := by
  apply ofCertificate C c57 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d45 C
  · exact d50 C
  · exact d52 C
  · exact d55 C
  · exact d56 C

def x58 := [8191,1663] ++ hL125
def y58 := [8807,6277,6143,5503,4127,3061,2063] ++ hL123
set_option maxHeartbeats 0 in
theorem c58 : windowCertificate [] x58 y58 8191 = true := by
  decide +kernel
theorem d58 (C : Ctx P m) : St P x58 y58 8191 → False := by
  apply ofCertificate C c58 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x59 := [1663] ++ hL125
def y59 := [4127,3061,2063] ++ hL123
set_option maxHeartbeats 0 in
theorem c59 : windowCertificate [(x58, y58, 8191)] x59 y59 3325 = true := by
  decide +kernel
theorem d59 (C : Ctx P m) : St P x59 y59 3325 → False := by
  apply ofCertificate C c59 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d58 C

def x60 := [131071,121453,60727,8191,7591] ++ hL203
def y60 := [262111,196583,132071,16381,12241,11743,8807] ++ hL235
set_option maxHeartbeats 0 in
theorem c60 : windowCertificate [] x60 y60 524281 = true := by
  decide +kernel
theorem d60 (C : Ctx P m) : St P x60 y60 524281 → False := by
  apply ofCertificate C c60 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x61 := [7591] ++ hL203
def y61 := hL235
set_option maxHeartbeats 0 in
theorem c61 : windowCertificate [(x60, y60, 524281)] x61 y61 7591 = true := by
  decide +kernel
theorem d61 (C : Ctx P m) : St P x61 y61 7591 → False := by
  apply ofCertificate C c61 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d60 C

def x62 := [16381,11743] ++ hL222
def y62 := [70457,30367,28031,12241] ++ hL268
set_option maxHeartbeats 0 in
theorem c62 : windowCertificate [] x62 y62 131041 = true := by
  decide +kernel
theorem d62 (C : Ctx P m) : St P x62 y62 131041 → False := by
  apply ofCertificate C c62 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x63 := [131071,97927,16381,12241] ++ hL222
def y63 := [149503,132071,57251,38167,30367,28031,24481,11743] ++ hL268
set_option maxHeartbeats 0 in
theorem c63 : windowCertificate [] x63 y63 131071 = true := by
  decide +kernel
theorem d63 (C : Ctx P m) : St P x63 y63 131071 → False := by
  apply ofCertificate C c63 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x64 := [149503,131071,16381,12241] ++ hL222
def y64 := [146891,132071,97927,57251,38167,30367,28031,24481,11743] ++ hL268
set_option maxHeartbeats 0 in
theorem c64 : windowCertificate [] x64 y64 149503 = true := by
  decide +kernel
theorem d64 (C : Ctx P m) : St P x64 y64 149503 → False := by
  apply ofCertificate C c64 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x65 := [16381,12241] ++ hL222
def y65 := [57251,38167,30367,28031,24481,11743] ++ hL268
set_option maxHeartbeats 0 in
theorem c65 : windowCertificate [(x63, y63, 131071), (x64, y64, 149503)] x65 y65 65521 = true := by
  decide +kernel
theorem d65 (C : Ctx P m) : St P x65 y65 65521 → False := by
  apply ofCertificate C c65 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d63 C
  · exact d64 C

def x66 := [524287,131071,30367,24481,12241] ++ hL222
def y66 := [786431,262111,196583,182201,132071,60733,28031,16381,11743] ++ hL268
set_option maxHeartbeats 0 in
theorem c66 : windowCertificate [] x66 y66 524287 = true := by
  decide +kernel
theorem d66 (C : Ctx P m) : St P x66 y66 524287 → False := by
  apply ofCertificate C c66 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x67 := [38167,24481,12241] ++ hL222
def y67 := [30367,28031,16381,11743] ++ hL268
set_option maxHeartbeats 0 in
theorem c67 : windowCertificate [] x67 y67 76333 = true := by
  decide +kernel
theorem d67 (C : Ctx P m) : St P x67 y67 76333 → False := by
  apply ofCertificate C c67 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x68 := [24481,12241] ++ hL222
def y68 := [28031,16381,11743] ++ hL268
set_option maxHeartbeats 0 in
theorem c68 : windowCertificate [(x66, y66, 524287), (x67, y67, 76333)] x68 y68 24481 = true := by
  decide +kernel
theorem d68 (C : Ctx P m) : St P x68 y68 24481 → False := by
  apply ofCertificate C c68 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d66 C
  · exact d67 C

def x69 := [12241] ++ hL222
def y69 := [28031,24481,16381,11743] ++ hL268
set_option maxHeartbeats 0 in
theorem c69 : windowCertificate [] x69 y69 24481 = true := by
  decide +kernel
theorem d69 (C : Ctx P m) : St P x69 y69 24481 → False := by
  apply ofCertificate C c69 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x70 := hL222
def y70 := hL259
set_option maxHeartbeats 0 in
theorem c70 : windowCertificate [(x62, y62, 131041), (x65, y65, 65521), (x68, y68, 24481), (x69, y69, 24481)] x70 y70 8191 = true := by
  decide +kernel
theorem d70 (C : Ctx P m) : St P x70 y70 8191 → False := by
  apply ofCertificate C c70 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d62 C
  · exact d65 C
  · exact d68 C
  · exact d69 C

def x71 := [524287,391711,131071,12241,11743,9343] ++ hL203
def y71 := [563663,146891,132071,97927,70457,24481,8807,8191] ++ hL248
set_option maxHeartbeats 0 in
theorem c71 : windowCertificate [] x71 y71 524287 = true := by
  decide +kernel
theorem d71 (C : Ctx P m) : St P x71 y71 524287 → False := by
  apply ofCertificate C c71 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x72 := [9343] ++ hL203
def y72 := [8807,8191] ++ hL248
set_option maxHeartbeats 0 in
theorem c72 : windowCertificate [(x71, y71, 524287)] x72 y72 9343 = true := by
  decide +kernel
theorem d72 (C : Ctx P m) : St P x72 y72 9343 → False := by
  apply ofCertificate C c72 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d71 C

def x73 := [12241,11743,8191,6277] ++ hL180
def y73 := [75323,70457,24481,16381,12553,8807] ++ hL247
set_option maxHeartbeats 0 in
theorem c73 : windowCertificate [] x73 y73 97921 = true := by
  decide +kernel
theorem d73 (C : Ctx P m) : St P x73 y73 97921 → False := by
  apply ofCertificate C c73 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x74 := [131071,97927,12553,12241,8191,6277] ++ hL180
def y74 := [57251,38167,24481,16381,11743,8807] ++ hL247
set_option maxHeartbeats 0 in
theorem c74 : windowCertificate [] x74 y74 131071 = true := by
  decide +kernel
theorem d74 (C : Ctx P m) : St P x74 y74 131071 → False := by
  apply ofCertificate C c74 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x75 := [131071,12553,12241,8191,6277] ++ hL180
def y75 := [146891,97927,57251,38167,24481,16381,11743,8807] ++ hL247
set_option maxHeartbeats 0 in
theorem c75 : windowCertificate [] x75 y75 131071 = true := by
  decide +kernel
theorem d75 (C : Ctx P m) : St P x75 y75 131071 → False := by
  apply ofCertificate C c75 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x76 := [12241,8191,6277] ++ hL180
def y76 := [11743,8807] ++ hL247
set_option maxHeartbeats 0 in
theorem c76 : windowCertificate [(x74, y74, 131071), (x75, y75, 131071)] x76 y76 12241 = true := by
  decide +kernel
theorem d76 (C : Ctx P m) : St P x76 y76 12241 → False := by
  apply ofCertificate C c76 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d74 C
  · exact d75 C

def x77 := [8191,6277] ++ hL180
def y77 := [8807] ++ hL247
set_option maxHeartbeats 0 in
theorem c77 : windowCertificate [(x73, y73, 97921), (x76, y76, 12241)] x77 y77 8191 = true := by
  decide +kernel
theorem d77 (C : Ctx P m) : St P x77 y77 8191 → False := by
  apply ofCertificate C c77 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d73 C
  · exact d76 C

def x78 := [60727,12241,11743,8191,7591] ++ hL180
def y78 := [70457,66047,33023,24481,16381,8807] ++ hL258
set_option maxHeartbeats 0 in
theorem c78 : windowCertificate [] x78 y78 60727 = true := by
  decide +kernel
theorem d78 (C : Ctx P m) : St P x78 y78 60727 → False := by
  apply ofCertificate C c78 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x79 := [12241,11743,8191,7591] ++ hL180
def y79 := [16381,8807] ++ hL258
set_option maxHeartbeats 0 in
theorem c79 : windowCertificate [(x78, y78, 60727)] x79 y79 24481 = true := by
  decide +kernel
theorem d79 (C : Ctx P m) : St P x79 y79 24481 → False := by
  apply ofCertificate C c79 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d78 C

def x80 := [7591] ++ hL180
def y80 := hL258
set_option maxHeartbeats 0 in
theorem c80 : windowCertificate [(x79, y79, 24481)] x80 y80 7591 = true := by
  decide +kernel
theorem d80 (C : Ctx P m) : St P x80 y80 7591 → False := by
  apply ofCertificate C c80 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d79 C

def x81 := [16777183,16158367,6267367,4194271,783421,524287,391711,131071,16381,12241,11743,9343,8191] ++ hL180
def y81 := [12855967,8454143,6868991,5110871,4820987,4579327,4226297,3587711,3145721,1048573,896927,858623,803497,786431,563663,528383,393143,146891,97927,71551,70457,66047,33023,24481,8807,7591] ++ hL258
set_option maxHeartbeats 0 in
theorem c81 : windowCertificate [] x81 y81 16777183 = true := by
  decide +kernel
theorem d81 (C : Ctx P m) : St P x81 y81 16777183 → False := by
  apply ofCertificate C c81 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x82 := [6267367,4194271,783421,524287,391711,131071,16381,12241,11743,9343,8191] ++ hL180
def y82 := [12855967,8454143,6868991,5110871,4820987,4579327,4226297,3587711,3145721,1048573,896927,858623,803497,786431,563663,528383,393143,146891,97927,71551,70457,66047,33023,24481,8807,7591] ++ hL258
set_option maxHeartbeats 0 in
theorem c82 : windowCertificate [(x81, y81, 16777183)] x82 y82 12534733 = true := by
  decide +kernel
theorem d82 (C : Ctx P m) : St P x82 y82 12534733 → False := by
  apply ofCertificate C c82 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d81 C

def x83 := [4194271,783421,524287,391711,131071,16381,12241,11743,9343,8191] ++ hL180
def y83 := [5110871,4820987,4579327,4226297,3587711,3145721,1048573,896927,858623,803497,786431,563663,528383,393143,146891,97927,71551,70457,66047,33023,24481,8807,7591] ++ hL258
set_option maxHeartbeats 0 in
theorem c83 : windowCertificate [(x82, y82, 12534733)] x83 y83 4194271 = true := by
  decide +kernel
theorem d83 (C : Ctx P m) : St P x83 y83 4194271 → False := by
  apply ofCertificate C c83 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d82 C

def x84 := [524287,391711,131071,16381,12241,11743,9343,8191] ++ hL180
def y84 := [563663,528383,393143,146891,97927,71551,70457,66047,33023,24481,8807,7591] ++ hL258
set_option maxHeartbeats 0 in
theorem c84 : windowCertificate [(x83, y83, 4194271)] x84 y84 524287 = true := by
  decide +kernel
theorem d84 (C : Ctx P m) : St P x84 y84 524287 → False := by
  apply ofCertificate C c84 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d83 C

def x85 := [16381,12241,11743,9343,8191] ++ hL180
def y85 := [71551,70457,66047,33023,24481,8807,7591] ++ hL258
set_option maxHeartbeats 0 in
theorem c85 : windowCertificate [(x84, y84, 524287)] x85 y85 65521 = true := by
  decide +kernel
theorem d85 (C : Ctx P m) : St P x85 y85 65521 → False := by
  apply ofCertificate C c85 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d84 C

def x86 := [9343,8191] ++ hL180
def y86 := [8807,7591] ++ hL258
set_option maxHeartbeats 0 in
theorem c86 : windowCertificate [(x85, y85, 65521)] x86 y86 9343 = true := by
  decide +kernel
theorem d86 (C : Ctx P m) : St P x86 y86 9343 → False := by
  apply ofCertificate C c86 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d85 C

def x87 := [8191] ++ hL180
def y87 := [9343,8807,7591] ++ hL258
set_option maxHeartbeats 0 in
theorem c87 : windowCertificate [] x87 y87 8191 = true := by
  decide +kernel
theorem d87 (C : Ctx P m) : St P x87 y87 8191 → False := by
  apply ofCertificate C c87 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x88 := hL150
def y88 := hL201
set_option maxHeartbeats 0 in
theorem c88 : windowCertificate [(x61, y61, 7591), (x70, y70, 8191), (x72, y72, 9343), (x77, y77, 8191), (x80, y80, 7591), (x86, y86, 9343), (x87, y87, 8191)] x88 y88 3061 = true := by
  decide +kernel
theorem d88 (C : Ctx P m) : St P x88 y88 3061 → False := by
  apply ofCertificate C c88 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d61 C
  · exact d70 C
  · exact d72 C
  · exact d77 C
  · exact d80 C
  · exact d86 C
  · exact d87 C

def x89 := hL93
def y89 := hL123
set_option maxHeartbeats 0 in
theorem c89 : windowCertificate [(x59, y59, 3325), (x88, y88, 3061)] x89 y89 1529 = true := by
  decide +kernel
theorem d89 (C : Ctx P m) : St P x89 y89 1529 → False := by
  apply ofCertificate C c89 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d59 C
  · exact d88 C

def x90 := hL93
def y90 := hL61
set_option maxHeartbeats 0 in
theorem c90 : windowCertificate [(x44, y44, 1048573), (x57, y57, 8191), (x89, y89, 1529)] x90 y90 383 = true := by
  decide +kernel
theorem d90 (C : Ctx P m) : St P x90 y90 383 → False := by
  apply ofCertificate C c90 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d44 C
  · exact d57 C
  · exact d89 C

def x91 := hL53
def y91 := hL44
set_option maxHeartbeats 0 in
theorem c91 : windowCertificate [(x90, y90, 383)] x91 y91 289 = true := by
  decide +kernel
theorem d91 (C : Ctx P m) : St P x91 y91 289 → False := by
  apply ofCertificate C c91 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d90 C

def x92 := [3181] ++ hL90
def y92 := [195071,156971,131071,79103,76343,73727,48767,39551,29663,26423,26161,25447,18287,14831,13183,11743,9887,8807,8191,6361,6143,4943] ++ hL255
set_option maxHeartbeats 0 in
theorem c92 : windowCertificate [] x92 y92 203521 = true := by
  decide +kernel
theorem d92 (C : Ctx P m) : St P x92 y92 203521 → False := by
  apply ofCertificate C c92 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x93 := [3181] ++ hL90
def y93 := [79103,76343,73727,48767,39551,29663,26423,26161,25447,18287,14831,13183,11743,9887,8807,8191,6361,6143,4943] ++ hL255
set_option maxHeartbeats 0 in
theorem c93 : windowCertificate [(x92, y92, 203521)] x93 y93 101761 = true := by
  decide +kernel
theorem d93 (C : Ctx P m) : St P x93 y93 101761 → False := by
  apply ofCertificate C c93 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d92 C

def x94 := [4127] ++ hL90
def y94 := [11743,9887,9397,8807,8191,7621,7103,6143,4943] ++ hL264
set_option maxHeartbeats 0 in
theorem c94 : windowCertificate [] x94 y94 8253 = true := by
  decide +kernel
theorem d94 (C : Ctx P m) : St P x94 y94 8253 → False := by
  apply ofCertificate C c94 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x95 := [4943] ++ hL90
def y95 := [8807,8191,7103,6143,5503] ++ hL273
set_option maxHeartbeats 0 in
theorem c95 : windowCertificate [] x95 y95 4943 = true := by
  decide +kernel
theorem d95 (C : Ctx P m) : St P x95 y95 4943 → False := by
  apply ofCertificate C c95 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x96 := [243871,7621] ++ hL129
def y96 := [294911,195071,137177,132071,131071,99053,73727,48767,26423,18287,15241,11743,8807,8191] ++ hL297
set_option maxHeartbeats 0 in
theorem c96 : windowCertificate [] x96 y96 243871 = true := by
  decide +kernel
theorem d96 (C : Ctx P m) : St P x96 y96 243871 → False := by
  apply ofCertificate C c96 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x97 := [7621] ++ hL129
def y97 := [99053,73727,48767,26423,18287,15241,11743,8807,8191] ++ hL297
set_option maxHeartbeats 0 in
theorem c97 : windowCertificate [(x96, y96, 243871)] x97 y97 121921 = true := by
  decide +kernel
theorem d97 (C : Ctx P m) : St P x97 y97 121921 → False := by
  apply ofCertificate C c97 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d96 C

def x98 := [79103] ++ hL155
def y98 := [372871,262111,196583,195071,162947,132071,131071,108631] ++ hL470
set_option maxHeartbeats 0 in
theorem c98 : windowCertificate [] x98 y98 316409 = true := by
  decide +kernel
theorem d98 (C : Ctx P m) : St P x98 y98 316409 → False := by
  apply ofCertificate C c98 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x99 := [91463] ++ hL155
def y99 := [262111,196583,195071,132071,131071] ++ hL474
set_option maxHeartbeats 0 in
theorem c99 : windowCertificate [] x99 y99 365849 = true := by
  decide +kernel
theorem d99 (C : Ctx P m) : St P x99 y99 365849 → False := by
  apply ofCertificate C c99 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x100 := [1048447,131071,108631] ++ hL155
def y100 := [2096893,1397761,786431,780287,589751,524287,294911,262111,210943,196583,195071,156971,132071] ++ hL478
set_option maxHeartbeats 0 in
theorem c100 : windowCertificate [] x100 y100 4193785 = true := by
  decide +kernel
theorem d100 (C : Ctx P m) : St P x100 y100 4193785 → False := by
  apply ofCertificate C c100 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x101 := [524287,210943,108631] ++ hL155
def y101 := [786431,780287,589751,294911,262111,196583,195071,156971,132071,131071] ++ hL478
set_option maxHeartbeats 0 in
theorem c101 : windowCertificate [] x101 y101 524287 = true := by
  decide +kernel
theorem d101 (C : Ctx P m) : St P x101 y101 524287 → False := by
  apply ofCertificate C c101 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x102 := [262111,108631] ++ hL155
def y102 := [294911,210943,196583,195071,156971,132071,131071] ++ hL478
set_option maxHeartbeats 0 in
theorem c102 : windowCertificate [] x102 y102 524221 = true := by
  decide +kernel
theorem d102 (C : Ctx P m) : St P x102 y102 524221 → False := by
  apply ofCertificate C c102 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x103 := [108631] ++ hL155
def y103 := [196583,195071,156971,132071,131071] ++ hL478
set_option maxHeartbeats 0 in
theorem c103 : windowCertificate [(x101, y101, 524287), (x102, y102, 524221)] x103 y103 108631 = true := by
  decide +kernel
theorem d103 (C : Ctx P m) : St P x103 y103 108631 → False := by
  apply ofCertificate C c103 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d101 C
  · exact d102 C

def x104 := [108631] ++ hL155
def y104 := [156971,132071,131071] ++ hL478
set_option maxHeartbeats 0 in
theorem c104 : windowCertificate [(x103, y103, 108631)] x104 y104 108631 = true := by
  decide +kernel
theorem d104 (C : Ctx P m) : St P x104 y104 108631 → False := by
  apply ofCertificate C c104 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d103 C

def x105 := [108631] ++ hL155
def y105 := hL478
set_option maxHeartbeats 0 in
theorem c105 : windowCertificate [(x100, y100, 4193785), (x104, y104, 108631)] x105 y105 108631 = true := by
  decide +kernel
theorem d105 (C : Ctx P m) : St P x105 y105 108631 → False := by
  apply ofCertificate C c105 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d100 C
  · exact d104 C

def x106 := [4194271,524287,131071,121951] ++ hL155
def y106 := [4681727,3382271,3145721,2926823,2195117,1397761,1048573,1048447,845567,786431,780287,589751,372871,294911,262111,196583,195071,132071] ++ hL480
set_option maxHeartbeats 0 in
theorem c106 : windowCertificate [] x106 y106 4194271 = true := by
  decide +kernel
theorem d106 (C : Ctx P m) : St P x106 y106 4194271 → False := by
  apply ofCertificate C c106 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x107 := [2096893,1397761,1048447,131071,121951] ++ hL155
def y107 := [3382271,2926823,2795521,2195117,845567,786431,780287,589751,524287,372871,294911,262111,196583,195071,132071] ++ hL480
set_option maxHeartbeats 0 in
theorem c107 : windowCertificate [] x107 y107 4193785 = true := by
  decide +kernel
theorem d107 (C : Ctx P m) : St P x107 y107 4193785 → False := by
  apply ofCertificate C c107 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x108 := [131071,121951] ++ hL155
def y108 := [845567,786431,780287,589751,524287,372871,294911,262111,196583,195071,132071] ++ hL480
set_option maxHeartbeats 0 in
theorem c108 : windowCertificate [(x107, y107, 4193785)] x108 y108 524281 = true := by
  decide +kernel
theorem d108 (C : Ctx P m) : St P x108 y108 524281 → False := by
  apply ofCertificate C c108 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d107 C

def x109 := [131071,121951] ++ hL155
def y109 := [372871,294911,262111,196583,195071,132071] ++ hL480
set_option maxHeartbeats 0 in
theorem c109 : windowCertificate [(x106, y106, 4194271), (x108, y108, 524281)] x109 y109 524281 = true := by
  decide +kernel
theorem d109 (C : Ctx P m) : St P x109 y109 524281 → False := by
  apply ofCertificate C c109 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d106 C
  · exact d108 C

def x110 := [262111,121951] ++ hL155
def y110 := [372871,294911,196583,195071,132071,131071] ++ hL480
set_option maxHeartbeats 0 in
theorem c110 : windowCertificate [] x110 y110 524221 = true := by
  decide +kernel
theorem d110 (C : Ctx P m) : St P x110 y110 524221 → False := by
  apply ofCertificate C c110 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x111 := [121951] ++ hL155
def y111 := [196583,195071,132071,131071] ++ hL480
set_option maxHeartbeats 0 in
theorem c111 : windowCertificate [(x110, y110, 524221)] x111 y111 243901 = true := by
  decide +kernel
theorem d111 (C : Ctx P m) : St P x111 y111 243901 → False := by
  apply ofCertificate C c111 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d110 C

def x112 := [67108351,53995063,6749383,1048573,524287,132071] ++ hL193
def y112 := [232783871,153976831,143182847,115482623,58639523,57741311,49938431,41388791,36077567,33292033,14435327,6291437,4194271,2797273,2607167,1209631,1048447,907223,786431,780287,731711,451103,372871,262111,210943,196583,195071,182927,162947,156971] ++ hL482
set_option maxHeartbeats 0 in
theorem c112 : windowCertificate [] x112 y112 268433401 = true := by
  decide +kernel
theorem d112 (C : Ctx P m) : St P x112 y112 268433401 → False := by
  apply ofCertificate C c112 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x113 := [1209631,524287,132071] ++ hL193
def y113 := [3145721,1048573,1048447,907223,786431,780287,731711,451103,372871,262111,210943,196583,195071,182927,162947,156971] ++ hL482
set_option maxHeartbeats 0 in
theorem c113 : windowCertificate [] x113 y113 2419261 = true := by
  decide +kernel
theorem d113 (C : Ctx P m) : St P x113 y113 2419261 → False := by
  apply ofCertificate C c113 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x114 := [524287,132071] ++ hL193
def y114 := [907223,786431,780287,731711,451103,372871,262111,210943,196583,195071,182927,162947,156971] ++ hL482
set_option maxHeartbeats 0 in
theorem c114 : windowCertificate [(x112, y112, 268433401), (x113, y113, 2419261)] x114 y114 524287 = true := by
  decide +kernel
theorem d114 (C : Ctx P m) : St P x114 y114 524287 → False := by
  apply ofCertificate C c114 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d112 C
  · exact d113 C

def x115 := [156971] ++ hL193
def y115 := [196583,162947] ++ hL484
set_option maxHeartbeats 0 in
theorem c115 : windowCertificate [] x115 y115 156971 = true := by
  decide +kernel
theorem d115 (C : Ctx P m) : St P x115 y115 156971 → False := by
  apply ofCertificate C c115 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x116 := [1048447,524287,162947] ++ hL193
def y116 := [977681,786431,780287,262111,210943,196583,195071] ++ hL486
set_option maxHeartbeats 0 in
theorem c116 : windowCertificate [] x116 y116 1048447 = true := by
  decide +kernel
theorem d116 (C : Ctx P m) : St P x116 y116 1048447 → False := by
  apply ofCertificate C c116 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x117 := [182927] ++ hL193
def y117 := [262111,196583,195071] ++ hL488
set_option maxHeartbeats 0 in
theorem c117 : windowCertificate [] x117 y117 365853 = true := by
  decide +kernel
theorem d117 (C : Ctx P m) : St P x117 y117 365853 → False := by
  apply ofCertificate C c117 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x118 := [524287,407221,195071] ++ hL193
def y118 := [907223,786431,262111,210943,196583] ++ hL490
set_option maxHeartbeats 0 in
theorem c118 : windowCertificate [] x118 y118 524287 = true := by
  decide +kernel
theorem d118 (C : Ctx P m) : St P x118 y118 524287 → False := by
  apply ofCertificate C c118 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x119 := [4194271,2096893,1209631,1048573,1048447,524287,195071] ++ hL193
def y119 := [6291437,4886663,907223,786431,731711,407221,262111,210943,196583] ++ hL490
set_option maxHeartbeats 0 in
theorem c119 : windowCertificate [] x119 y119 8388541 = true := by
  decide +kernel
theorem d119 (C : Ctx P m) : St P x119 y119 8388541 → False := by
  apply ofCertificate C c119 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x120 := [195071] ++ hL193
def y120 := [407221,262111,210943,196583] ++ hL490
set_option maxHeartbeats 0 in
theorem c120 : windowCertificate [(x119, y119, 8388541)] x120 y120 390141 = true := by
  decide +kernel
theorem d120 (C : Ctx P m) : St P x120 y120 390141 → False := by
  apply ofCertificate C c120 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d119 C

def x121 := [1209631,524287,407221,196583] ++ hL193
def y121 := [1048573,907223,786431,780287,372871,210943] ++ hL491
set_option maxHeartbeats 0 in
theorem c121 : windowCertificate [] x121 y121 2419261 = true := by
  decide +kernel
theorem d121 (C : Ctx P m) : St P x121 y121 2419261 → False := by
  apply ofCertificate C c121 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x122 := [33554167,5591041,4194271,3145327,2795521,1397761,1209631,1048573,524287,196583] ++ hL193
def y122 := [232783871,201325001,67092491,38708191,29031143,9677047,6291437,907223,786431,780287,731711,451103,407221,372871,210943] ++ hL491
set_option maxHeartbeats 0 in
theorem c122 : windowCertificate [] x122 y122 268433329 = true := by
  decide +kernel
theorem d122 (C : Ctx P m) : St P x122 y122 268433329 → False := by
  apply ofCertificate C c122 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x123 := [1048573,524287,196583] ++ hL193
def y123 := [907223,786431,780287,731711,451103,407221,372871,210943] ++ hL491
set_option maxHeartbeats 0 in
theorem c123 : windowCertificate [(x122, y122, 268433329)] x123 y123 1048573 = true := by
  decide +kernel
theorem d123 (C : Ctx P m) : St P x123 y123 1048573 → False := by
  apply ofCertificate C c123 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d122 C

def x124 := [196583] ++ hL193
def y124 := [210943] ++ hL491
set_option maxHeartbeats 0 in
theorem c124 : windowCertificate [(x121, y121, 2419261), (x123, y123, 1048573)] x124 y124 196583 = true := by
  decide +kernel
theorem d124 (C : Ctx P m) : St P x124 y124 196583 → False := by
  apply ofCertificate C c124 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d121 C
  · exact d123 C

def x125 := [19396213,16777183,524287,262111] ++ hL210
def y125 := [30375791,26846783,18874367,15643007,14435327,13423391,8386571,4886663,4717997,4681727,4194271,3382271,3145721,2607167,1397761,1353311,1265657,1048573,845567,786431,780287,681983,524221,451103,407221,372871,294911] ++ hL492
set_option maxHeartbeats 0 in
theorem c125 : windowCertificate [] x125 y125 19396213 = true := by
  decide +kernel
theorem d125 (C : Ctx P m) : St P x125 y125 19396213 → False := by
  apply ofCertificate C c125 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x126 := [16777183,524287,262111] ++ hL210
def y126 := [33292033,30375791,26846783,19396213,18874367,15643007,14435327,13423391,8386571,4886663,4717997,4681727,4194271,3382271,3145721,2607167,1397761,1353311,1265657,1048573,845567,786431,780287,681983,524221,451103,407221,372871,294911] ++ hL492
set_option maxHeartbeats 0 in
theorem c126 : windowCertificate [] x126 y126 16777183 = true := by
  decide +kernel
theorem d126 (C : Ctx P m) : St P x126 y126 16777183 → False := by
  apply ofCertificate C c126 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x127 := [524287,262111] ++ hL210
def y127 := [15643007,14435327,13423391,8386571,4886663,4717997,4681727,4194271,3382271,3145721,2607167,1397761,1353311,1265657,1048573,845567,786431,780287,681983,524221,451103,407221,372871,294911] ++ hL492
set_option maxHeartbeats 0 in
theorem c127 : windowCertificate [(x125, y125, 19396213), (x126, y126, 16777183)] x127 y127 16777153 = true := by
  decide +kernel
theorem d127 (C : Ctx P m) : St P x127 y127 16777153 → False := by
  apply ofCertificate C c127 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d125 C
  · exact d126 C

def x128 := [262111] ++ hL210
def y128 := [780287,681983,524287,524221,451103,407221,372871,294911] ++ hL492
set_option maxHeartbeats 0 in
theorem c128 : windowCertificate [] x128 y128 524221 = true := by
  decide +kernel
theorem d128 (C : Ctx P m) : St P x128 y128 524221 → False := by
  apply ofCertificate C c128 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x129 := [262111] ++ hL210
def y129 := [524221,451103,407221,372871,294911] ++ hL492
set_option maxHeartbeats 0 in
theorem c129 : windowCertificate [(x127, y127, 16777153), (x128, y128, 524221)] x129 y129 524221 = true := by
  decide +kernel
theorem d129 (C : Ctx P m) : St P x129 y129 524221 → False := by
  apply ofCertificate C c129 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d127 C
  · exact d128 C

def x130 := [33554167,16777183,4194271,1048447,524287,372871] ++ hL210
def y130 := [150976367,107386847,100663097,77585077,62439127,60751583,58639967,39093311,33810431,30375791,18874367,17897807,6290681,4886663,3145721,2096893,1265657,1048573,786431,745741,681983,589751,407221] ++ hL496
set_option maxHeartbeats 0 in
theorem c130 : windowCertificate [] x130 y130 134216665 = true := by
  decide +kernel
theorem d130 (C : Ctx P m) : St P x130 y130 134216665 → False := by
  apply ofCertificate C c130 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x131 := [1048447,524287,372871] ++ hL210
def y131 := [2096893,1265657,1048573,786431,745741,681983,589751,407221] ++ hL496
set_option maxHeartbeats 0 in
theorem c131 : windowCertificate [(x130, y130, 134216665)] x131 y131 2096893 = true := by
  decide +kernel
theorem d131 (C : Ctx P m) : St P x131 y131 2096893 → False := by
  apply ofCertificate C c131 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d130 C

def x132 := [524287,372871] ++ hL210
def y132 := [745741,681983,589751,407221] ++ hL496
set_option maxHeartbeats 0 in
theorem c132 : windowCertificate [(x131, y131, 2096893)] x132 y132 524287 = true := by
  decide +kernel
theorem d132 (C : Ctx P m) : St P x132 y132 524287 → False := by
  apply ofCertificate C c132 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d131 C

def x133 := [372871] ++ hL210
def y133 := [681983,589751,524287,407221] ++ hL496
set_option maxHeartbeats 0 in
theorem c133 : windowCertificate [] x133 y133 745741 = true := by
  decide +kernel
theorem d133 (C : Ctx P m) : St P x133 y133 745741 → False := by
  apply ofCertificate C c133 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x134 := [16777183,2096893,1048447,524287,407221] ++ hL210
def y134 := [60751583,49938431,37744073,36077567,33292033,30375791,29319911,26846783,18874367,13423391,12581357,9773303,7329977,4681727,4194271,3382271,3145721,1265657,1048573,845567,786431,780287,589751] ++ hL498
set_option maxHeartbeats 0 in
theorem c134 : windowCertificate [] x134 y134 33554365 = true := by
  decide +kernel
theorem d134 (C : Ctx P m) : St P x134 y134 33554365 → False := by
  apply ofCertificate C c134 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x135 := [1048447,524287,407221] ++ hL210
def y135 := [1265657,1048573,845567,786431,780287,589751] ++ hL498
set_option maxHeartbeats 0 in
theorem c135 : windowCertificate [(x134, y134, 33554365)] x135 y135 2096893 = true := by
  decide +kernel
theorem d135 (C : Ctx P m) : St P x135 y135 2096893 → False := by
  apply ofCertificate C c135 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d134 C

def x136 := [524287,407221] ++ hL210
def y136 := [780287,589751] ++ hL498
set_option maxHeartbeats 0 in
theorem c136 : windowCertificate [(x135, y135, 2096893)] x136 y136 524287 = true := by
  decide +kernel
theorem d136 (C : Ctx P m) : St P x136 y136 524287 → False := by
  apply ofCertificate C c136 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d135 C

def x137 := [1397761,1048447,786431,524287] ++ hL210
def y137 := [1265657,1048573,780287,681983,589751,451103,407221] ++ hL498
set_option maxHeartbeats 0 in
theorem c137 : windowCertificate [] x137 y137 1397761 = true := by
  decide +kernel
theorem d137 (C : Ctx P m) : St P x137 y137 1397761 → False := by
  apply ofCertificate C c137 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x138 := [786431,524287] ++ hL210
def y138 := [780287,681983,589751,451103,407221] ++ hL498
set_option maxHeartbeats 0 in
theorem c138 : windowCertificate [(x137, y137, 1397761)] x138 y138 786431 = true := by
  decide +kernel
theorem d138 (C : Ctx P m) : St P x138 y138 786431 → False := by
  apply ofCertificate C c138 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d137 C

def x139 := [67108351,5591041,2795521,1397761,1265657,1048573,1048447,524287] ++ hL210
def y139 := [121503071,77585077,67092491,36077567,30375767,6291437,6290681,4194271,2607167,2096893,845567,786431,780287,681983,589751,451103,407221] ++ hL498
set_option maxHeartbeats 0 in
theorem c139 : windowCertificate [] x139 y139 134216701 = true := by
  decide +kernel
theorem d139 (C : Ctx P m) : St P x139 y139 134216701 → False := by
  apply ofCertificate C c139 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x140 := [1397761,1048573,1048447,524287] ++ hL210
def y140 := [1353311,1265657,845567,786431,780287,681983,589751,451103,407221] ++ hL498
set_option maxHeartbeats 0 in
theorem c140 : windowCertificate [] x140 y140 1397761 = true := by
  decide +kernel
theorem d140 (C : Ctx P m) : St P x140 y140 1397761 → False := by
  apply ofCertificate C c140 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x141 := [1048447,524287] ++ hL210
def y141 := [1048573,845567,786431,780287,681983,589751,451103,407221] ++ hL498
set_option maxHeartbeats 0 in
theorem c141 : windowCertificate [] x141 y141 1048447 = true := by
  decide +kernel
theorem d141 (C : Ctx P m) : St P x141 y141 1048447 → False := by
  apply ofCertificate C c141 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x142 := [524287] ++ hL210
def y142 := [845567,786431,780287,681983,589751,451103,407221] ++ hL498
set_option maxHeartbeats 0 in
theorem c142 : windowCertificate [(x139, y139, 134216701), (x140, y140, 1397761), (x141, y141, 1048447)] x142 y142 524287 = true := by
  decide +kernel
theorem d142 (C : Ctx P m) : St P x142 y142 524287 → False := by
  apply ofCertificate C c142 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d139 C
  · exact d140 C
  · exact d141 C

def x143 := hL210
def y143 := [451103,407221] ++ hL498
set_option maxHeartbeats 0 in
theorem c143 : windowCertificate [(x138, y138, 786431), (x142, y142, 524287)] x143 y143 421885 = true := by
  decide +kernel
theorem d143 (C : Ctx P m) : St P x143 y143 421885 → False := by
  apply ofCertificate C c143 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d138 C
  · exact d142 C

def x144 := hL210
def y144 := hL492
set_option maxHeartbeats 0 in
theorem c144 : windowCertificate [(x129, y129, 524221), (x132, y132, 524287), (x133, y133, 745741), (x136, y136, 524287), (x143, y143, 421885)] x144 y144 210943 = true := by
  decide +kernel
theorem d144 (C : Ctx P m) : St P x144 y144 210943 → False := by
  apply ofCertificate C c144 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d129 C
  · exact d132 C
  · exact d133 C
  · exact d136 C
  · exact d143 C

def x145 := [4194271,524287,524221,372871] ++ hL211
def y145 := [17897807,17561087,16777183,10202561,9435977,8780543,7593983,4886663,4534471,3145721,1048573,786431,745741,731711,681983,548783,407221] ++ hL495
set_option maxHeartbeats 0 in
theorem c145 : windowCertificate [] x145 y145 16777081 = true := by
  decide +kernel
theorem d145 (C : Ctx P m) : St P x145 y145 16777081 → False := by
  apply ofCertificate C c145 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x146 := [67108351,16777183,4534471,524287,524221,372871] ++ hL211
def y146 := [107386847,100663097,75487823,18874367,17897807,9435977,4194271,3145721,1048573,786431,745741,731711,681983,548783,407221] ++ hL495
set_option maxHeartbeats 0 in
theorem c146 : windowCertificate [] x146 y146 134216701 = true := by
  decide +kernel
theorem d146 (C : Ctx P m) : St P x146 y146 134216701 → False := by
  apply ofCertificate C c146 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x147 := [524287,524221,372871] ++ hL211
def y147 := [4194271,3145721,1048573,786431,745741,731711,681983,548783,407221] ++ hL495
set_option maxHeartbeats 0 in
theorem c147 : windowCertificate [(x146, y146, 134216701)] x147 y147 4194289 = true := by
  decide +kernel
theorem d147 (C : Ctx P m) : St P x147 y147 4194289 → False := by
  apply ofCertificate C c147 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d146 C

def x148 := [524221,372871] ++ hL211
def y148 := [407221] ++ hL495
set_option maxHeartbeats 0 in
theorem c148 : windowCertificate [(x145, y145, 16777081), (x147, y147, 4194289)] x148 y148 524221 = true := by
  decide +kernel
theorem d148 (C : Ctx P m) : St P x148 y148 524221 → False := by
  apply ofCertificate C c148 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d145 C
  · exact d147 C

def x149 := [745741,524287,372871] ++ hL211
def y149 := [1048573,786431,731711,681983,548783,524221,407221] ++ hL495
set_option maxHeartbeats 0 in
theorem c149 : windowCertificate [] x149 y149 2982961 = true := by
  decide +kernel
theorem d149 (C : Ctx P m) : St P x149 y149 2982961 → False := by
  apply ofCertificate C c149 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x150 := [372871] ++ hL211
def y150 := hL495
set_option maxHeartbeats 0 in
theorem c150 : windowCertificate [(x148, y148, 524221), (x149, y149, 2982961)] x150 y150 372871 = true := by
  decide +kernel
theorem d150 (C : Ctx P m) : St P x150 y150 372871 → False := by
  apply ofCertificate C c150 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d148 C
  · exact d149 C

def x151 := [524287,524221,407221] ++ hL211
def y151 := [2721671,1209631,1048573,907223,845567,786431,780287,680417] ++ hL497
set_option maxHeartbeats 0 in
theorem c151 : windowCertificate [] x151 y151 2097145 = true := by
  decide +kernel
theorem d151 (C : Ctx P m) : St P x151 y151 2097145 → False := by
  apply ofCertificate C c151 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x152 := [524287,407221] ++ hL211
def y152 := [780287,680417,524221] ++ hL497
set_option maxHeartbeats 0 in
theorem c152 : windowCertificate [] x152 y152 524287 = true := by
  decide +kernel
theorem d152 (C : Ctx P m) : St P x152 y152 524287 → False := by
  apply ofCertificate C c152 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x153 := [407221] ++ hL211
def y153 := [524221] ++ hL497
set_option maxHeartbeats 0 in
theorem c153 : windowCertificate [(x152, y152, 524287)] x153 y153 407221 = true := by
  decide +kernel
theorem d153 (C : Ctx P m) : St P x153 y153 407221 → False := by
  apply ofCertificate C c153 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d152 C

def x154 := [1397761,1048573,786431,524287,524221] ++ hL211
def y154 := [36077567,18874343,16783643,16773131,14515583,9437171,6291437,4194271,2797273,2795521,2607167,1209631,907223,780287,731711,681983,680417,548783] ++ hL500
set_option maxHeartbeats 0 in
theorem c154 : windowCertificate [] x154 y154 44728321 = true := by
  decide +kernel
theorem d154 (C : Ctx P m) : St P x154 y154 44728321 → False := by
  apply ofCertificate C c154 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x155 := [786431,524287,524221] ++ hL211
def y155 := [1048573,907223,780287,731711,681983,680417,548783] ++ hL500
set_option maxHeartbeats 0 in
theorem c155 : windowCertificate [] x155 y155 786431 = true := by
  decide +kernel
theorem d155 (C : Ctx P m) : St P x155 y155 786431 → False := by
  apply ofCertificate C c155 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x156 := [9677047,2795521,1397761,1209631,1048573,524287,524221] ++ hL211
def y156 := [33546251,18874367,18874313,9435977,6291437,5591041,4194271,1353311,907223,845567,786431,780287,731711,681983,680417,548783] ++ hL500
set_option maxHeartbeats 0 in
theorem c156 : windowCertificate [] x156 y156 38708185 = true := by
  decide +kernel
theorem d156 (C : Ctx P m) : St P x156 y156 38708185 → False := by
  apply ofCertificate C c156 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x157 := [1397761,1209631,1048573,524287,524221] ++ hL211
def y157 := [1353311,907223,845567,786431,780287,731711,681983,680417,548783] ++ hL500
set_option maxHeartbeats 0 in
theorem c157 : windowCertificate [(x156, y156, 38708185)] x157 y157 2795521 = true := by
  decide +kernel
theorem d157 (C : Ctx P m) : St P x157 y157 2795521 → False := by
  apply ofCertificate C c157 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d156 C

def x158 := [1048573,524287,524221] ++ hL211
def y158 := [907223,845567,786431,780287,731711,681983,680417,548783] ++ hL500
set_option maxHeartbeats 0 in
theorem c158 : windowCertificate [(x157, y157, 2795521)] x158 y158 1048573 = true := by
  decide +kernel
theorem d158 (C : Ctx P m) : St P x158 y158 1048573 → False := by
  apply ofCertificate C c158 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d157 C

def x159 := [524287,524221] ++ hL211
def y159 := [845567,786431,780287,731711,681983,680417,548783] ++ hL500
set_option maxHeartbeats 0 in
theorem c159 : windowCertificate [(x158, y158, 1048573)] x159 y159 524287 = true := by
  decide +kernel
theorem d159 (C : Ctx P m) : St P x159 y159 524287 → False := by
  apply ofCertificate C c159 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d158 C

def x160 := [524287,524221] ++ hL211
def y160 := [681983,680417,548783] ++ hL500
set_option maxHeartbeats 0 in
theorem c160 : windowCertificate [(x154, y154, 44728321), (x155, y155, 786431), (x159, y159, 524287)] x160 y160 524287 = true := by
  decide +kernel
theorem d160 (C : Ctx P m) : St P x160 y160 524287 → False := by
  apply ofCertificate C c160 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d154 C
  · exact d155 C
  · exact d159 C

def x161 := [524287] ++ hL211
def y161 := [780287,731711,681983,680417,548783,524221] ++ hL500
set_option maxHeartbeats 0 in
theorem c161 : windowCertificate [] x161 y161 524287 = true := by
  decide +kernel
theorem d161 (C : Ctx P m) : St P x161 y161 524287 → False := by
  apply ofCertificate C c161 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x162 := hL211
def y162 := hL500
set_option maxHeartbeats 0 in
theorem c162 : windowCertificate [(x160, y160, 524287), (x161, y161, 524287)] x162 y162 524221 = true := by
  decide +kernel
theorem d162 (C : Ctx P m) : St P x162 y162 524221 → False := by
  apply ofCertificate C c162 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d160 C
  · exact d161 C

def x163 := [786431,745741,524287,407221,372871] ++ hL193
def y163 := [1048447,589751,294911,262111] ++ hL493
set_option maxHeartbeats 0 in
theorem c163 : windowCertificate [] x163 y163 786431 = true := by
  decide +kernel
theorem d163 (C : Ctx P m) : St P x163 y163 786431 → False := by
  apply ofCertificate C c163 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x164 := [1048447,745741,524287,407221,372871] ++ hL193
def y164 := [786431,589751,294911,262111] ++ hL493
set_option maxHeartbeats 0 in
theorem c164 : windowCertificate [] x164 y164 1048447 = true := by
  decide +kernel
theorem d164 (C : Ctx P m) : St P x164 y164 1048447 → False := by
  apply ofCertificate C c164 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x165 := [524287,407221,372871] ++ hL193
def y165 := [589751,294911,262111] ++ hL493
set_option maxHeartbeats 0 in
theorem c165 : windowCertificate [(x163, y163, 786431), (x164, y164, 1048447)] x165 y165 524287 = true := by
  decide +kernel
theorem d165 (C : Ctx P m) : St P x165 y165 524287 → False := by
  apply ofCertificate C c165 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d163 C
  · exact d164 C

def x166 := [524287,372871] ++ hL193
def y166 := [731711,681983,589751,548783,407221,294911,262111] ++ hL493
set_option maxHeartbeats 0 in
theorem c166 : windowCertificate [] x166 y166 524287 = true := by
  decide +kernel
theorem d166 (C : Ctx P m) : St P x166 y166 524287 → False := by
  apply ofCertificate C c166 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x167 := [524287] ++ hL193
def y167 := [780287,731711,681983,680417,589751,548783,451103,407221,372871,294911,262111] ++ hL493
set_option maxHeartbeats 0 in
theorem c167 : windowCertificate [] x167 y167 524287 = true := by
  decide +kernel
theorem d167 (C : Ctx P m) : St P x167 y167 524287 → False := by
  apply ofCertificate C c167 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x168 := hL193
def y168 := [372871,294911,262111] ++ hL493
set_option maxHeartbeats 0 in
theorem c168 : windowCertificate [(x167, y167, 524287)] x168 y168 262141 = true := by
  decide +kernel
theorem d168 (C : Ctx P m) : St P x168 y168 262141 → False := by
  apply ofCertificate C c168 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d167 C

def x169 := hL193
def y169 := hL493
set_option maxHeartbeats 0 in
theorem c169 : windowCertificate [(x150, y150, 372871), (x151, y151, 2097145), (x153, y153, 407221), (x162, y162, 524221), (x165, y165, 524287), (x166, y166, 524287), (x168, y168, 262141)] x169 y169 131071 = true := by
  decide +kernel
theorem d169 (C : Ctx P m) : St P x169 y169 131071 → False := by
  apply ofCertificate C c169 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d150 C
  · exact d151 C
  · exact d153 C
  · exact d162 C
  · exact d165 C
  · exact d166 C
  · exact d168 C

def x170 := hL193
def y170 := hL490
set_option maxHeartbeats 0 in
theorem c170 : windowCertificate [(x118, y118, 524287), (x120, y120, 390141), (x124, y124, 196583), (x144, y144, 210943), (x169, y169, 131071)] x170 y170 131071 = true := by
  decide +kernel
theorem d170 (C : Ctx P m) : St P x170 y170 131071 → False := by
  apply ofCertificate C c170 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d118 C
  · exact d120 C
  · exact d124 C
  · exact d144 C
  · exact d169 C

def x171 := hL193
def y171 := hL482
set_option maxHeartbeats 0 in
theorem c171 : windowCertificate [(x114, y114, 524287), (x115, y115, 156971), (x116, y116, 1048447), (x117, y117, 365853), (x170, y170, 131071)] x171 y171 131071 = true := by
  decide +kernel
theorem d171 (C : Ctx P m) : St P x171 y171 131071 → False := by
  apply ofCertificate C c171 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d114 C
  · exact d115 C
  · exact d116 C
  · exact d117 C
  · exact d170 C

def x172 := [132071] ++ hL155
def y172 := [196583,195071,182927,162947,156971,131071] ++ hL482
set_option maxHeartbeats 0 in
theorem c172 : windowCertificate [] x172 y172 132071 = true := by
  decide +kernel
theorem d172 (C : Ctx P m) : St P x172 y172 132071 → False := by
  apply ofCertificate C c172 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x173 := [372871,262111,210943] ++ hL155
def y173 := [294911,196583,195071,182927,162947,156971,132071,131071] ++ hL482
set_option maxHeartbeats 0 in
theorem c173 : windowCertificate [] x173 y173 372871 = true := by
  decide +kernel
theorem d173 (C : Ctx P m) : St P x173 y173 372871 → False := by
  apply ofCertificate C c173 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x174 := [210943] ++ hL155
def y174 := [294911,262111,196583,195071,182927,162947,156971,132071,131071] ++ hL482
set_option maxHeartbeats 0 in
theorem c174 : windowCertificate [] x174 y174 210943 = true := by
  decide +kernel
theorem d174 (C : Ctx P m) : St P x174 y174 210943 → False := by
  apply ofCertificate C c174 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x175 := [262111] ++ hL155
def y175 := [294911,210943,196583,195071,182927,162947,156971,132071,131071] ++ hL482
set_option maxHeartbeats 0 in
theorem c175 : windowCertificate [] x175 y175 262111 = true := by
  decide +kernel
theorem d175 (C : Ctx P m) : St P x175 y175 262111 → False := by
  apply ofCertificate C c175 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x176 := hL155
def y176 := [196583,195071,182927,162947,156971,132071,131071] ++ hL482
set_option maxHeartbeats 0 in
theorem c176 : windowCertificate [(x173, y173, 372871), (x174, y174, 210943), (x175, y175, 262111)] x176 y176 131041 = true := by
  decide +kernel
theorem d176 (C : Ctx P m) : St P x176 y176 131041 → False := by
  apply ofCertificate C c176 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d173 C
  · exact d174 C
  · exact d175 C

def x177 := hL155
def y177 := [182927,162947,156971,132071,131071] ++ hL482
set_option maxHeartbeats 0 in
theorem c177 : windowCertificate [(x176, y176, 131041)] x177 y177 131041 = true := by
  decide +kernel
theorem d177 (C : Ctx P m) : St P x177 y177 131041 → False := by
  apply ofCertificate C c177 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d176 C

def x178 := hL155
def y178 := [156971,132071,131071] ++ hL482
set_option maxHeartbeats 0 in
theorem c178 : windowCertificate [(x177, y177, 131041)] x178 y178 131041 = true := by
  decide +kernel
theorem d178 (C : Ctx P m) : St P x178 y178 131041 → False := by
  apply ofCertificate C c178 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d177 C

def x179 := hL155
def y179 := hL474
set_option maxHeartbeats 0 in
theorem c179 : windowCertificate [(x99, y99, 365849), (x105, y105, 108631), (x109, y109, 524281), (x111, y111, 243901), (x171, y171, 131071), (x172, y172, 132071), (x178, y178, 131041)] x179 y179 65521 = true := by
  decide +kernel
theorem d179 (C : Ctx P m) : St P x179 y179 65521 → False := by
  apply ofCertificate C c179 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d99 C
  · exact d105 C
  · exact d109 C
  · exact d111 C
  · exact d171 C
  · exact d172 C
  · exact d178 C

def x180 := [524287,210943,131071,75181,37591,11743] ++ hL129
def y180 := [1048573,786431,563663,294911,211373,132071,99053,79103,73727,70457,39551,29663,26161,18287,14831,14207,13183,9887,9397,8807,8191] ++ hL306
set_option maxHeartbeats 0 in
theorem c180 : windowCertificate [] x180 y180 1048573 = true := by
  decide +kernel
theorem d180 (C : Ctx P m) : St P x180 y180 1048573 → False := by
  apply ofCertificate C c180 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x181 := [131071,75181,37591,11743] ++ hL129
def y181 := [99053,79103,73727,70457,39551,29663,26161,18287,14831,14207,13183,9887,9397,8807,8191] ++ hL306
set_option maxHeartbeats 0 in
theorem c181 : windowCertificate [(x180, y180, 1048573)] x181 y181 131071 = true := by
  decide +kernel
theorem d181 (C : Ctx P m) : St P x181 y181 131071 → False := by
  apply ofCertificate C c181 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d180 C

def x182 := [37591,11743] ++ hL129
def y182 := [39551,29663,26161,18287,14831,14207,13183,9887,9397,8807,8191] ++ hL306
set_option maxHeartbeats 0 in
theorem c182 : windowCertificate [(x181, y181, 131071)] x182 y182 37591 = true := by
  decide +kernel
theorem d182 (C : Ctx P m) : St P x182 y182 37591 → False := by
  apply ofCertificate C c182 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d181 C

def x183 := [11743] ++ hL129
def y183 := [18287,14831,14207,13183,9887,9397,8807,8191] ++ hL306
set_option maxHeartbeats 0 in
theorem c183 : windowCertificate [(x182, y182, 37591)] x183 y183 23485 = true := by
  decide +kernel
theorem d183 (C : Ctx P m) : St P x183 y183 23485 → False := by
  apply ofCertificate C c183 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d182 C

def x184 := hL129
def y184 := [13183,11743,9887,9397,8807,8191] ++ hL306
set_option maxHeartbeats 0 in
theorem c184 : windowCertificate [] x184 y184 11005 = true := by
  decide +kernel
theorem d184 (C : Ctx P m) : St P x184 y184 11005 → False := by
  apply ofCertificate C c184 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x185 := hL129
def y185 := [8807,8191] ++ hL306
set_option maxHeartbeats 0 in
theorem c185 : windowCertificate [(x183, y183, 23485), (x184, y184, 11005)] x185 y185 5503 = true := by
  decide +kernel
theorem d185 (C : Ctx P m) : St P x185 y185 5503 → False := by
  apply ofCertificate C c185 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d183 C
  · exact d184 C

def x186 := hL129
def y186 := hL306
set_option maxHeartbeats 0 in
theorem c186 : windowCertificate [(x98, y98, 316409), (x179, y179, 65521), (x185, y185, 5503)] x186 y186 5503 = true := by
  decide +kernel
theorem d186 (C : Ctx P m) : St P x186 y186 5503 → False := by
  apply ofCertificate C c186 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d98 C
  · exact d179 C
  · exact d185 C

def x187 := [67108351,16777183,1048447] ++ hL227
def y187 := [78021263,60741983,54001663,36077567,32319487,27591793,25358303,25161727,23231237,14515583,14434943,13605887,8454143,7592747,6290681,6059903,4811647,4194271,3401471,3145721,2358911,2096893,2019967,1572607,1209631,1048573] ++ hL489
set_option maxHeartbeats 0 in
theorem c187 : windowCertificate [] x187 y187 67108351 = true := by
  decide +kernel
theorem d187 (C : Ctx P m) : St P x187 y187 67108351 → False := by
  apply ofCertificate C c187 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x188 := [1048447] ++ hL227
def y188 := [25358303,25161727,23231237,16777183,14515583,14434943,13605887,8454143,7592747,6290681,6059903,4811647,4194271,3401471,3145721,2358911,2096893,2019967,1572607,1209631,1048573] ++ hL489
set_option maxHeartbeats 0 in
theorem c188 : windowCertificate [] x188 y188 16775137 = true := by
  decide +kernel
theorem d188 (C : Ctx P m) : St P x188 y188 16775137 → False := by
  apply ofCertificate C c188 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x189 := [1048447] ++ hL227
def y189 := [14515583,14434943,13605887,8454143,7592747,6290681,6059903,4811647,4194271,3401471,3145721,2358911,2096893,2019967,1572607,1209631,1048573] ++ hL489
set_option maxHeartbeats 0 in
theorem c189 : windowCertificate [(x187, y187, 67108351), (x188, y188, 16775137)] x189 y189 16775137 = true := by
  decide +kernel
theorem d189 (C : Ctx P m) : St P x189 y189 16775137 → False := by
  apply ofCertificate C c189 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d187 C
  · exact d188 C

def x190 := [25161727,1048573] ++ hL227
def y190 := [40496303,36077567,32319487,27591793,23231237,18036581,16906223,14515583,14434943,13605887,8454143,7592747,6749383,6291437,6059903,4811647,4194271,3401471,2358911,2019967,1572607,1209631,1048447] ++ hL489
set_option maxHeartbeats 0 in
theorem c190 : windowCertificate [] x190 y190 25161727 = true := by
  decide +kernel
theorem d190 (C : Ctx P m) : St P x190 y190 25161727 → False := by
  apply ofCertificate C c190 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x191 := [1048573] ++ hL227
def y191 := [27591793,25358303,25161727,23231237,18036581,16906223,14515583,14434943,13605887,8454143,7592747,6749383,6291437,6059903,4811647,4194271,3401471,2358911,2019967,1572607,1209631,1048447] ++ hL489
set_option maxHeartbeats 0 in
theorem c191 : windowCertificate [] x191 y191 16777153 = true := by
  decide +kernel
theorem d191 (C : Ctx P m) : St P x191 y191 16777153 → False := by
  apply ofCertificate C c191 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x192 := [1209631] ++ hL227
def y192 := [4194271,3145721,2358911,1572607,1048573,1048447] ++ hL489
set_option maxHeartbeats 0 in
theorem c192 : windowCertificate [] x192 y192 2419261 = true := by
  decide +kernel
theorem d192 (C : Ctx P m) : St P x192 y192 2419261 → False := by
  apply ofCertificate C c192 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x193 := [4194271,1572607] ++ hL227
def y193 := [14515583,14434943,13605887,9435641,8454143,6749383,6059903,4811647,3401471,3145721,2019967,1209631,1048573,1048447] ++ hL489
set_option maxHeartbeats 0 in
theorem c193 : windowCertificate [] x193 y193 16777081 = true := by
  decide +kernel
theorem d193 (C : Ctx P m) : St P x193 y193 16777081 → False := by
  apply ofCertificate C c193 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x194 := [1572607] ++ hL227
def y194 := [4194271,3401471,3145721,2019967,1209631,1048573,1048447] ++ hL489
set_option maxHeartbeats 0 in
theorem c194 : windowCertificate [] x194 y194 3145213 = true := by
  decide +kernel
theorem d194 (C : Ctx P m) : St P x194 y194 3145213 → False := by
  apply ofCertificate C c194 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x195 := [2019967] ++ hL227
def y195 := [3145721,2358911,1572607,1209631,1048573,1048447] ++ hL489
set_option maxHeartbeats 0 in
theorem c195 : windowCertificate [] x195 y195 4039933 = true := by
  decide +kernel
theorem d195 (C : Ctx P m) : St P x195 y195 4039933 → False := by
  apply ofCertificate C c195 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x196 := hL227
def y196 := [1209631,1048573,1048447] ++ hL489
set_option maxHeartbeats 0 in
theorem c196 : windowCertificate [(x193, y193, 16777081), (x194, y194, 3145213), (x195, y195, 4039933)] x196 y196 1048573 = true := by
  decide +kernel
theorem d196 (C : Ctx P m) : St P x196 y196 1048573 → False := by
  apply ofCertificate C c196 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d193 C
  · exact d194 C
  · exact d195 C

def x197 := [1209631,1048447] ++ hL209
def y197 := [907223,786431,757487,566911,528383,524287] ++ hL479
set_option maxHeartbeats 0 in
theorem c197 : windowCertificate [] x197 y197 1209631 = true := by
  decide +kernel
theorem d197 (C : Ctx P m) : St P x197 y197 1209631 → False := by
  apply ofCertificate C c197 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x198 := hL209
def y198 := [907223,786431,757487,566911,528383,524287] ++ hL479
set_option maxHeartbeats 0 in
theorem c198 : windowCertificate [(x197, y197, 1209631)] x198 y198 524281 = true := by
  decide +kernel
theorem d198 (C : Ctx P m) : St P x198 y198 524281 → False := by
  apply ofCertificate C c198 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d197 C

def x199 := hL209
def y199 := hL479
set_option maxHeartbeats 0 in
theorem c199 : windowCertificate [(x189, y189, 16775137), (x190, y190, 25161727), (x191, y191, 16777153), (x192, y192, 2419261), (x196, y196, 1048573), (x198, y198, 524281)] x199 y199 524281 = true := by
  decide +kernel
theorem d199 (C : Ctx P m) : St P x199 y199 524281 → False := by
  apply ofCertificate C c199 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d189 C
  · exact d190 C
  · exact d191 C
  · exact d192 C
  · exact d196 C
  · exact d198 C

def x200 := [262111,210943] ++ hL192
def y200 := [504991,196583,131071] ++ hL471
set_option maxHeartbeats 0 in
theorem c200 : windowCertificate [] x200 y200 524221 = true := by
  decide +kernel
theorem d200 (C : Ctx P m) : St P x200 y200 524221 → False := by
  apply ofCertificate C c200 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x201 := [210943] ++ hL192
def y201 := [262111,196583,131071] ++ hL471
set_option maxHeartbeats 0 in
theorem c201 : windowCertificate [] x201 y201 421885 = true := by
  decide +kernel
theorem d201 (C : Ctx P m) : St P x201 y201 421885 → False := by
  apply ofCertificate C c201 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x202 := [262111] ++ hL192
def y202 := [504991,210943,196583,131071] ++ hL471
set_option maxHeartbeats 0 in
theorem c202 : windowCertificate [] x202 y202 524221 = true := by
  decide +kernel
theorem d202 (C : Ctx P m) : St P x202 y202 524221 → False := by
  apply ofCertificate C c202 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x203 := hL192
def y203 := [210943,196583,131071] ++ hL471
set_option maxHeartbeats 0 in
theorem c203 : windowCertificate [(x202, y202, 524221)] x203 y203 150361 = true := by
  decide +kernel
theorem d203 (C : Ctx P m) : St P x203 y203 150361 → False := by
  apply ofCertificate C c203 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d202 C

def x204 := [108631] ++ hL157
def y204 := [131063,91463,79103,76367,66047,53147,48767,39551,38183,37591] ++ hL450
set_option maxHeartbeats 0 in
theorem c204 : windowCertificate [] x204 y204 108631 = true := by
  decide +kernel
theorem d204 (C : Ctx P m) : St P x204 y204 108631 → False := by
  apply ofCertificate C c204 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x205 := [131071] ++ hL157
def y205 := [196583,195071,182927,162947,156971,131063,121951,108631,91463,79103,76367,66047,53147,48767,39551,38183,37591] ++ hL450
set_option maxHeartbeats 0 in
theorem c205 : windowCertificate [] x205 y205 131071 = true := by
  decide +kernel
theorem d205 (C : Ctx P m) : St P x205 y205 131071 → False := by
  apply ofCertificate C c205 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x206 := hL157
def y206 := [108631,91463,79103,76367,66047,53147,48767,39551,38183,37591] ++ hL450
set_option maxHeartbeats 0 in
theorem c206 : windowCertificate [(x205, y205, 131071)] x206 y206 65521 = true := by
  decide +kernel
theorem d206 (C : Ctx P m) : St P x206 y206 65521 → False := by
  apply ofCertificate C c206 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d205 C

def x207 := [786271,524287,131071,24571,9397] ++ hL131
def y207 := [1048573,907223,786431,757487,566911,528383,504991,225527,210943,79103,66047,53147,49141,39551,33023,26573,18793,13183,11743,9887] ++ hL326
set_option maxHeartbeats 0 in
theorem c207 : windowCertificate [] x207 y207 786271 = true := by
  decide +kernel
theorem d207 (C : Ctx P m) : St P x207 y207 786271 → False := by
  apply ofCertificate C c207 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x208 := [524287,131071,24571,9397] ++ hL131
def y208 := [528383,504991,225527,210943,79103,66047,53147,49141,39551,33023,26573,18793,13183,11743,9887] ++ hL326
set_option maxHeartbeats 0 in
theorem c208 : windowCertificate [(x207, y207, 786271)] x208 y208 524287 = true := by
  decide +kernel
theorem d208 (C : Ctx P m) : St P x208 y208 524287 → False := by
  apply ofCertificate C c208 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d207 C

def x209 := [24571,9397] ++ hL131
def y209 := [79103,66047,53147,49141,39551,33023,26573,18793,13183,11743,9887] ++ hL326
set_option maxHeartbeats 0 in
theorem c209 : windowCertificate [(x208, y208, 524287)] x209 y209 98281 = true := by
  decide +kernel
theorem d209 (C : Ctx P m) : St P x209 y209 98281 → False := by
  apply ofCertificate C c209 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d208 C

def x210 := [1572511,210943,131071,49141,24571,11743] ++ hL131
def y210 := [49938431,33292033,16776191,16158367,14435327,11184127,8454143,5213891,4849367,4194271,2097023,1265657,1179383,786431,780287,699007,563663,528383,524287,451103,404113,305471,262127,195071,182927,156971,131063,121951,91463,79103,76367,70457,66047,53147,48767,39551,38183,37591,33023,26573,26161,14207,13183] ++ hL354
set_option maxHeartbeats 0 in
theorem c210 : windowCertificate [] x210 y210 50320321 = true := by
  decide +kernel
theorem d210 (C : Ctx P m) : St P x210 y210 50320321 → False := by
  apply ofCertificate C c210 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x211 := [67108351,50320351,22368223,2419057,1572511,1048573,699007,524287,131071,49141,24571,11743] ++ hL131
def y211 := [465567743,310377607,232783871,232229471,134209337,58057367,16776167,6291437,4194271,1179383,786431,731711,566911,563663,528383,451103,404113,305471,262127,210943,195071,182927,156971,131063,121951,91463,79103,76367,70457,66047,53147,48767,39551,38183,37591,33023,26573,26161,14207,13183] ++ hL354
set_option maxHeartbeats 0 in
theorem c211 : windowCertificate [] x211 y211 536866801 = true := by
  decide +kernel
theorem d211 (C : Ctx P m) : St P x211 y211 536866801 → False := by
  apply ofCertificate C c211 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x212 := [1048573,699007,524287,131071,49141,24571,11743] ++ hL131
def y212 := [1179383,786431,731711,566911,563663,528383,451103,404113,305471,262127,210943,195071,182927,156971,131063,121951,91463,79103,76367,70457,66047,53147,48767,39551,38183,37591,33023,26573,26161,14207,13183] ++ hL354
set_option maxHeartbeats 0 in
theorem c212 : windowCertificate [(x211, y211, 536866801)] x212 y212 1048573 = true := by
  decide +kernel
theorem d212 (C : Ctx P m) : St P x212 y212 1048573 → False := by
  apply ofCertificate C c212 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d211 C

def x213 := [131071,49141,24571,11743] ++ hL131
def y213 := [451103,404113,305471,262127,210943,195071,182927,156971,131063,121951,91463,79103,76367,70457,66047,53147,48767,39551,38183,37591,33023,26573,26161,14207,13183] ++ hL354
set_option maxHeartbeats 0 in
theorem c213 : windowCertificate [(x212, y212, 1048573)] x213 y213 524281 = true := by
  decide +kernel
theorem d213 (C : Ctx P m) : St P x213 y213 524281 → False := by
  apply ofCertificate C c213 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d212 C

def x214 := [131071,49141,24571,11743] ++ hL131
def y214 := [195071,182927,156971,131063,121951,91463,79103,76367,70457,66047,53147,48767,39551,38183,37591,33023,26573,26161,14207,13183] ++ hL354
set_option maxHeartbeats 0 in
theorem c214 : windowCertificate [(x210, y210, 50320321), (x213, y213, 524281)] x214 y214 131071 = true := by
  decide +kernel
theorem d214 (C : Ctx P m) : St P x214 y214 131071 → False := by
  apply ofCertificate C c214 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d210 C
  · exact d213 C

def x215 := [24571,11743] ++ hL131
def y215 := [48767,39551,38183,37591,33023,26573,26161,14207,13183] ++ hL354
set_option maxHeartbeats 0 in
theorem c215 : windowCertificate [(x214, y214, 131071)] x215 y215 49141 = true := by
  decide +kernel
theorem d215 (C : Ctx P m) : St P x215 y215 49141 → False := by
  apply ofCertificate C c215 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d214 C

def x216 := [37591,24571,13183] ++ hL131
def y216 := [66047,49141,33023,14207,11743] ++ hL354
set_option maxHeartbeats 0 in
theorem c216 : windowCertificate [] x216 y216 75181 = true := by
  decide +kernel
theorem d216 (C : Ctx P m) : St P x216 y216 75181 → False := by
  apply ofCertificate C c216 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x217 := [49141,24571,13183] ++ hL131
def y217 := [76367,66047,48767,38183,37591,33023,14207,11743] ++ hL354
set_option maxHeartbeats 0 in
theorem c217 : windowCertificate [] x217 y217 98281 = true := by
  decide +kernel
theorem d217 (C : Ctx P m) : St P x217 y217 98281 → False := by
  apply ofCertificate C c217 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x218 := hL131
def y218 := [11743] ++ hL354
set_option maxHeartbeats 0 in
theorem c218 : windowCertificate [(x216, y216, 75181), (x217, y217, 98281)] x218 y218 12285 = true := by
  decide +kernel
theorem d218 (C : Ctx P m) : St P x218 y218 12285 → False := by
  apply ofCertificate C c218 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d216 C
  · exact d217 C

def x219 := hL131
def y219 := hL326
set_option maxHeartbeats 0 in
theorem c219 : windowCertificate [(x209, y209, 98281), (x215, y215, 49141), (x218, y218, 12285)] x219 y219 6143 = true := by
  decide +kernel
theorem d219 (C : Ctx P m) : St P x219 y219 6143 → False := by
  apply ofCertificate C c219 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d209 C
  · exact d215 C
  · exact d218 C

def x220 := hL131
def y220 := hL296
set_option maxHeartbeats 0 in
theorem c220 : windowCertificate [(x199, y199, 524281), (x200, y200, 524221), (x201, y201, 421885), (x203, y203, 150361), (x204, y204, 108631), (x206, y206, 65521), (x219, y219, 6143)] x220 y220 6143 = true := by
  decide +kernel
theorem d220 (C : Ctx P m) : St P x220 y220 6143 → False := by
  apply ofCertificate C c220 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d199 C
  · exact d200 C
  · exact d201 C
  · exact d203 C
  · exact d204 C
  · exact d206 C
  · exact d219 C

def x221 := [131071,113647,26161] ++ hL158
def y221 := [196583,66047,52321,33023,28411] ++ hL360
set_option maxHeartbeats 0 in
theorem c221 : windowCertificate [] x221 y221 131071 = true := by
  decide +kernel
theorem d221 (C : Ctx P m) : St P x221 y221 131071 → False := by
  apply ofCertificate C c221 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x222 := [26161] ++ hL158
def y222 := [33023,28411] ++ hL360
set_option maxHeartbeats 0 in
theorem c222 : windowCertificate [(x221, y221, 131071)] x222 y222 52321 = true := by
  decide +kernel
theorem d222 (C : Ctx P m) : St P x222 y222 52321 → False := by
  apply ofCertificate C c222 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d221 C

def x223 := [262111,56821] ++ hL191
def y223 := [504991,372871,262127,210943,196583,195071,156971,131071,131063,79103,66047] ++ hL435
set_option maxHeartbeats 0 in
theorem c223 : windowCertificate [] x223 y223 524221 = true := by
  decide +kernel
theorem d223 (C : Ctx P m) : St P x223 y223 524221 → False := by
  apply ofCertificate C c223 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x224 := [524287,56821] ++ hL191
def y224 := [566911,528383,504991,372871,262127,262111,210943,196583,195071,156971,131071,131063,79103,66047] ++ hL435
set_option maxHeartbeats 0 in
theorem c224 : windowCertificate [] x224 y224 524287 = true := by
  decide +kernel
theorem d224 (C : Ctx P m) : St P x224 y224 524287 → False := by
  apply ofCertificate C c224 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x225 := [56821] ++ hL191
def y225 := [262127,262111,210943,196583,195071,156971,131071,131063,79103,66047] ++ hL435
set_option maxHeartbeats 0 in
theorem c225 : windowCertificate [(x224, y224, 524287)] x225 y225 227281 = true := by
  decide +kernel
theorem d225 (C : Ctx P m) : St P x225 y225 227281 → False := by
  apply ofCertificate C c225 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d224 C

def x226 := [262111,210943,131071] ++ hL191
def y226 := [340931,262127,196583,195071,156971,131063,79103,66047,56821] ++ hL435
set_option maxHeartbeats 0 in
theorem c226 : windowCertificate [] x226 y226 262111 = true := by
  decide +kernel
theorem d226 (C : Ctx P m) : St P x226 y226 262111 → False := by
  apply ofCertificate C c226 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x227 := [262111,131071] ++ hL191
def y227 := [340931,262127,210943,196583,195071,156971,131063,79103,66047,56821] ++ hL435
set_option maxHeartbeats 0 in
theorem c227 : windowCertificate [] x227 y227 262111 = true := by
  decide +kernel
theorem d227 (C : Ctx P m) : St P x227 y227 262111 → False := by
  apply ofCertificate C c227 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x228 := [131071] ++ hL191
def y228 := [196583,195071,156971,131063,79103,66047,56821] ++ hL435
set_option maxHeartbeats 0 in
theorem c228 : windowCertificate [(x226, y226, 262111), (x227, y227, 262111)] x228 y228 131071 = true := by
  decide +kernel
theorem d228 (C : Ctx P m) : St P x228 y228 131071 → False := by
  apply ofCertificate C c228 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d226 C
  · exact d227 C

def x229 := [210943] ++ hL191
def y229 := [196583,195071,156971,131071,131063,79103,66047,56821] ++ hL435
set_option maxHeartbeats 0 in
theorem c229 : windowCertificate [] x229 y229 210943 = true := by
  decide +kernel
theorem d229 (C : Ctx P m) : St P x229 y229 210943 → False := by
  apply ofCertificate C c229 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x230 := hL191
def y230 := hL435
set_option maxHeartbeats 0 in
theorem c230 : windowCertificate [(x223, y223, 524221), (x225, y225, 227281), (x228, y228, 131071), (x229, y229, 210943)] x230 y230 56821 = true := by
  decide +kernel
theorem d230 (C : Ctx P m) : St P x230 y230 56821 → False := by
  apply ofCertificate C c230 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d223 C
  · exact d225 C
  · exact d228 C
  · exact d229 C

def x231 := [11743] ++ hL132
def y231 := [9887,8807,8191] ++ hL295
set_option maxHeartbeats 0 in
theorem c231 : windowCertificate [] x231 y231 11743 = true := by
  decide +kernel
theorem d231 (C : Ctx P m) : St P x231 y231 11743 → False := by
  apply ofCertificate C c231 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x232 := [524287,15241] ++ hL159
def y232 := [845567,786431,780287,757487,731567,699007,589751,528383,504991,393191,372871,294911,284057,262127,262111,196583,195071,131071,131063,98297,73727,66047,48767,33023,26423,24767,18287,16381] ++ hL331
set_option maxHeartbeats 0 in
theorem c232 : windowCertificate [] x232 y232 524287 = true := by
  decide +kernel
theorem d232 (C : Ctx P m) : St P x232 y232 524287 → False := by
  apply ofCertificate C c232 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x233 := [15241] ++ hL159
def y233 := [504991,393191,372871,294911,284057,262127,262111,196583,195071,131071,131063,98297,73727,66047,48767,33023,26423,24767,18287,16381] ++ hL331
set_option maxHeartbeats 0 in
theorem c233 : windowCertificate [(x232, y232, 524287)] x233 y233 487681 = true := by
  decide +kernel
theorem d233 (C : Ctx P m) : St P x233 y233 487681 → False := by
  apply ofCertificate C c233 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d232 C

def x234 := [131071] ++ hL188
def y234 := [36070961,33548287,33292033,32319487,31459487,26846783,25362431,25164287,23411711,18874367,16781441,16776191,13423391,12678893,12482321,11184127,8779391,8454143,6059903,5852927,4681727,4226297,4194271,3901951,3382271,2272463,2194847,2097023,2019967,1136231,1097423,845567,786431,780287,757487,699007,528383,524287,504991,393191,393143,372871,294911,284057,262127,243871,195071,137177] ++ hL452
set_option maxHeartbeats 0 in
theorem c234 : windowCertificate [] x234 y234 33553921 = true := by
  decide +kernel
theorem d234 (C : Ctx P m) : St P x234 y234 33553921 → False := by
  apply ofCertificate C c234 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x235 := [131071] ++ hL188
def y235 := [33292033,32319487,31459487,26846783,25362431,25164287,23411711,18874367,16781441,16776191,13423391,12678893,12482321,11184127,8779391,8454143,6059903,5852927,4681727,4226297,4194271,3901951,3382271,2272463,2194847,2097023,2019967,1136231,1097423,845567,786431,780287,757487,699007,528383,524287,504991,393191,393143,372871,294911,284057,262127,243871,195071,137177] ++ hL452
set_option maxHeartbeats 0 in
theorem c235 : windowCertificate [(x234, y234, 33553921)] x235 y235 16776961 = true := by
  decide +kernel
theorem d235 (C : Ctx P m) : St P x235 y235 16776961 → False := by
  apply ofCertificate C c235 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d234 C

def x236 := [131071] ++ hL188
def y236 := [18874367,16781441,16776191,13423391,12678893,12482321,11184127,8779391,8454143,6059903,5852927,4681727,4226297,4194271,3901951,3382271,2272463,2194847,2097023,2019967,1136231,1097423,845567,786431,780287,757487,699007,528383,524287,504991,393191,393143,372871,294911,284057,262127,243871,195071,137177] ++ hL452
set_option maxHeartbeats 0 in
theorem c236 : windowCertificate [(x235, y235, 16776961)] x236 y236 16776961 = true := by
  decide +kernel
theorem d236 (C : Ctx P m) : St P x236 y236 16776961 → False := by
  apply ofCertificate C c236 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d235 C

def x237 := [524287,243871] ++ hL188
def y237 := [780287,757487,699007,528383,504991,487741,393191,393143,372871,294911,284057,262127,195071,137177,131071] ++ hL452
set_option maxHeartbeats 0 in
theorem c237 : windowCertificate [] x237 y237 524287 = true := by
  decide +kernel
theorem d237 (C : Ctx P m) : St P x237 y237 524287 → False := by
  apply ofCertificate C c237 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x238 := [243871] ++ hL188
def y238 := [504991,487741,393191,393143,372871,294911,284057,262127,195071,137177,131071] ++ hL452
set_option maxHeartbeats 0 in
theorem c238 : windowCertificate [(x237, y237, 524287)] x238 y238 487741 = true := by
  decide +kernel
theorem d238 (C : Ctx P m) : St P x238 y238 487741 → False := by
  apply ofCertificate C c238 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d237 C

def x239 := hL188
def y239 := [372871,294911,284057,262127,243871,195071,137177,131071] ++ hL452
set_option maxHeartbeats 0 in
theorem c239 : windowCertificate [] x239 y239 262081 = true := by
  decide +kernel
theorem d239 (C : Ctx P m) : St P x239 y239 262081 → False := by
  apply ofCertificate C c239 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x240 := hL188
def y240 := [294911,284057,262127,243871,195071,137177,131071] ++ hL452
set_option maxHeartbeats 0 in
theorem c240 : windowCertificate [(x239, y239, 262081)] x240 y240 262081 = true := by
  decide +kernel
theorem d240 (C : Ctx P m) : St P x240 y240 262081 → False := by
  apply ofCertificate C c240 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d239 C

def x241 := hL188
def y241 := [137177,131071] ++ hL452
set_option maxHeartbeats 0 in
theorem c241 : windowCertificate [(x238, y238, 487741), (x240, y240, 262081)] x241 y241 131041 = true := by
  decide +kernel
theorem d241 (C : Ctx P m) : St P x241 y241 131041 → False := by
  apply ofCertificate C c241 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d238 C
  · exact d240 C

def x242 := hL159
def y242 := [26423,24767,18287,16381] ++ hL347
set_option maxHeartbeats 0 in
theorem c242 : windowCertificate [] x242 y242 32761 = true := by
  decide +kernel
theorem d242 (C : Ctx P m) : St P x242 y242 32761 → False := by
  apply ofCertificate C c242 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x243 := hL133
def y243 := [8807,8191] ++ hL304
set_option maxHeartbeats 0 in
theorem c243 : windowCertificate [] x243 y243 7621 = true := by
  decide +kernel
theorem d243 (C : Ctx P m) : St P x243 y243 7621 → False := by
  apply ofCertificate C c243 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x244 := hL133
def y244 := hL304
set_option maxHeartbeats 0 in
theorem c244 : windowCertificate [(x233, y233, 487681), (x236, y236, 16776961), (x241, y241, 131041), (x242, y242, 32761), (x243, y243, 7621)] x244 y244 7621 = true := by
  decide +kernel
theorem d244 (C : Ctx P m) : St P x244 y244 7621 → False := by
  apply ofCertificate C c244 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d233 C
  · exact d236 C
  · exact d241 C
  · exact d242 C
  · exact d243 C

def x245 := [524287,131071,13183] ++ hL160
def y245 := [3401213,3348481,3145721,2097023,1048573,1048447,786431,780287,699007,528383,451103,404113,316391,305471,262127,262111,196583,195071,131063,105683,76367,66047,48767,38183,37591,35227,33023,16381,14207] ++ hL343
set_option maxHeartbeats 0 in
theorem c245 : windowCertificate [] x245 y245 2097145 = true := by
  decide +kernel
theorem d245 (C : Ctx P m) : St P x245 y245 2097145 → False := by
  apply ofCertificate C c245 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x246 := [524287,131071,13183] ++ hL160
def y246 := [786431,780287,699007,528383,451103,404113,316391,305471,262127,262111,196583,195071,131063,105683,76367,66047,48767,38183,37591,35227,33023,16381,14207] ++ hL343
set_option maxHeartbeats 0 in
theorem c246 : windowCertificate [(x245, y245, 2097145)] x246 y246 524287 = true := by
  decide +kernel
theorem d246 (C : Ctx P m) : St P x246 y246 524287 → False := by
  apply ofCertificate C c246 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d245 C

def x247 := [131071,13183] ++ hL160
def y247 := [528383,524287,451103,404113,316391,305471,262127,262111,196583,195071,131063,105683,76367,66047,48767,38183,37591,35227,33023,16381,14207] ++ hL343
set_option maxHeartbeats 0 in
theorem c247 : windowCertificate [] x247 y247 524281 = true := by
  decide +kernel
theorem d247 (C : Ctx P m) : St P x247 y247 524281 → False := by
  apply ofCertificate C c247 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x248 := [13183] ++ hL160
def y248 := [196583,195071,131071,131063,105683,76367,66047,48767,38183,37591,35227,33023,16381,14207] ++ hL343
set_option maxHeartbeats 0 in
theorem c248 : windowCertificate [] x248 y248 210913 = true := by
  decide +kernel
theorem d248 (C : Ctx P m) : St P x248 y248 210913 → False := by
  apply ofCertificate C c248 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x249 := [1048447,524287,210943,131071,75181,37591,35227] ++ hL160
def y249 := [845447,786431,528383,262111,196583,79103,66047,53147,39551,33023,26573,26161,16381,14207,13183] ++ hL343
set_option maxHeartbeats 0 in
theorem c249 : windowCertificate [] x249 y249 1048447 = true := by
  decide +kernel
theorem d249 (C : Ctx P m) : St P x249 y249 1048447 → False := by
  apply ofCertificate C c249 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x250 := [210943,131071,75181,37591,35227] ++ hL160
def y250 := [196583,79103,66047,53147,39551,33023,26573,26161,16381,14207,13183] ++ hL343
set_option maxHeartbeats 0 in
theorem c250 : windowCertificate [(x249, y249, 1048447)] x250 y250 210943 = true := by
  decide +kernel
theorem d250 (C : Ctx P m) : St P x250 y250 210943 → False := by
  apply ofCertificate C c250 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d249 C

def x251 := [524287,524221,262111,131071,75181,37591,35227] ++ hL160
def y251 := [528383,210943,196583,79103,66047,53147,39551,33023,26573,26161,16381,14207,13183] ++ hL343
set_option maxHeartbeats 0 in
theorem c251 : windowCertificate [] x251 y251 524287 = true := by
  decide +kernel
theorem d251 (C : Ctx P m) : St P x251 y251 524287 → False := by
  apply ofCertificate C c251 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x252 := [131071,75181,37591,35227] ++ hL160
def y252 := [210943,196583,79103,66047,53147,39551,33023,26573,26161,16381,14207,13183] ++ hL343
set_option maxHeartbeats 0 in
theorem c252 : windowCertificate [(x251, y251, 524287)] x252 y252 131071 = true := by
  decide +kernel
theorem d252 (C : Ctx P m) : St P x252 y252 131071 → False := by
  apply ofCertificate C c252 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d251 C

def x253 := [37591,35227] ++ hL160
def y253 := [66047,53147,39551,33023,26573,26161,16381,14207,13183] ++ hL343
set_option maxHeartbeats 0 in
theorem c253 : windowCertificate [(x250, y250, 210943), (x252, y252, 131071)] x253 y253 75181 = true := by
  decide +kernel
theorem d253 (C : Ctx P m) : St P x253 y253 75181 → False := by
  apply ofCertificate C c253 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d250 C
  · exact d252 C

def x254 := hL160
def y254 := [16381,14207,13183] ++ hL343
set_option maxHeartbeats 0 in
theorem c254 : windowCertificate [(x253, y253, 75181)] x254 y254 17613 = true := by
  decide +kernel
theorem d254 (C : Ctx P m) : St P x254 y254 17613 → False := by
  apply ofCertificate C c254 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d253 C

def x255 := [131071,11743] ++ hL162
def y255 := [1935781,1048447,786431,589751,566911,563663,528383,524287,294911,262111,225527,211373,210943,196583,79103,73727,70457,66047,53147,39551,33023,29663,26573,24767,18793,16381,14831,13183] ++ hL341
set_option maxHeartbeats 0 in
theorem c255 : windowCertificate [] x255 y255 2097121 = true := by
  decide +kernel
theorem d255 (C : Ctx P m) : St P x255 y255 2097121 → False := by
  apply ofCertificate C c255 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x256 := [524287,210943,11743] ++ hL162
def y256 := [589751,563663,528383,294911,262111,225527,211373,196583,131071,79103,73727,70457,66047,53147,39551,33023,29663,26573,24767,18793,16381,14831,13183] ++ hL341
set_option maxHeartbeats 0 in
theorem c256 : windowCertificate [] x256 y256 524287 = true := by
  decide +kernel
theorem d256 (C : Ctx P m) : St P x256 y256 524287 → False := by
  apply ofCertificate C c256 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x257 := [262111,11743] ++ hL162
def y257 := [524221,294911,225527,211373,210943,196583,131071,79103,73727,70457,66047,53147,39551,33023,29663,26573,24767,18793,16381,14831,13183] ++ hL341
set_option maxHeartbeats 0 in
theorem c257 : windowCertificate [] x257 y257 524221 = true := by
  decide +kernel
theorem d257 (C : Ctx P m) : St P x257 y257 524221 → False := by
  apply ofCertificate C c257 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x258 := [524287,11743] ++ hL162
def y258 := [528383,294911,262111,225527,211373,210943,196583,131071,79103,73727,70457,66047,53147,39551,33023,29663,26573,24767,18793,16381,14831,13183] ++ hL341
set_option maxHeartbeats 0 in
theorem c258 : windowCertificate [] x258 y258 524287 = true := by
  decide +kernel
theorem d258 (C : Ctx P m) : St P x258 y258 524287 → False := by
  apply ofCertificate C c258 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x259 := [11743] ++ hL162
def y259 := [225527,211373,210943,196583,131071,79103,73727,70457,66047,53147,39551,33023,29663,26573,24767,18793,16381,14831,13183] ++ hL341
set_option maxHeartbeats 0 in
theorem c259 : windowCertificate [(x257, y257, 524221), (x258, y258, 524287)] x259 y259 187873 = true := by
  decide +kernel
theorem d259 (C : Ctx P m) : St P x259 y259 187873 → False := by
  apply ofCertificate C c259 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d257 C
  · exact d258 C

def x260 := [11743] ++ hL162
def y260 := [131071,79103,73727,70457,66047,53147,39551,33023,29663,26573,24767,18793,16381,14831,13183] ++ hL341
set_option maxHeartbeats 0 in
theorem c260 : windowCertificate [(x256, y256, 524287), (x259, y259, 187873)] x260 y260 187873 = true := by
  decide +kernel
theorem d260 (C : Ctx P m) : St P x260 y260 187873 → False := by
  apply ofCertificate C c260 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d256 C
  · exact d259 C

def x261 := [504991,262111,131071,13183] ++ hL162
def y261 := [316391,294911,284057,225527,196583,73727,66047,33023,26423,24767,18793,16381] ++ hL356
set_option maxHeartbeats 0 in
theorem c261 : windowCertificate [] x261 y261 504991 = true := by
  decide +kernel
theorem d261 (C : Ctx P m) : St P x261 y261 504991 → False := by
  apply ofCertificate C c261 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x262 := [524287,524221,262111,131071,13183] ++ hL162
def y262 := [757487,528383,504991,316391,294911,284057,225527,196583,73727,66047,33023,26423,24767,18793,16381] ++ hL356
set_option maxHeartbeats 0 in
theorem c262 : windowCertificate [] x262 y262 524287 = true := by
  decide +kernel
theorem d262 (C : Ctx P m) : St P x262 y262 524287 → False := by
  apply ofCertificate C c262 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x263 := [262111,131071,13183] ++ hL162
def y263 := [504991,316391,294911,284057,225527,196583,73727,66047,33023,26423,24767,18793,16381] ++ hL356
set_option maxHeartbeats 0 in
theorem c263 : windowCertificate [(x262, y262, 524287)] x263 y263 524221 = true := by
  decide +kernel
theorem d263 (C : Ctx P m) : St P x263 y263 524221 → False := by
  apply ofCertificate C c263 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d262 C

def x264 := [131071,13183] ++ hL162
def y264 := [316391,294911,284057,262111,225527,196583,73727,66047,33023,26423,24767,18793,16381] ++ hL356
set_option maxHeartbeats 0 in
theorem c264 : windowCertificate [] x264 y264 262141 = true := by
  decide +kernel
theorem d264 (C : Ctx P m) : St P x264 y264 262141 → False := by
  apply ofCertificate C c264 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x265 := [131071,13183] ++ hL162
def y265 := [225527,196583,73727,66047,33023,26423,24767,18793,16381] ++ hL356
set_option maxHeartbeats 0 in
theorem c265 : windowCertificate [(x261, y261, 504991), (x263, y263, 524221), (x264, y264, 262141)] x265 y265 131071 = true := by
  decide +kernel
theorem d265 (C : Ctx P m) : St P x265 y265 131071 → False := by
  apply ofCertificate C c265 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d261 C
  · exact d263 C
  · exact d264 C

def x266 := [131071,13183] ++ hL162
def y266 := [73727,66047,33023,26423,24767,18793,16381] ++ hL356
set_option maxHeartbeats 0 in
theorem c266 : windowCertificate [(x265, y265, 131071)] x266 y266 131071 = true := by
  decide +kernel
theorem d266 (C : Ctx P m) : St P x266 y266 131071 → False := by
  apply ofCertificate C c266 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d265 C

def x267 := [13183] ++ hL162
def y267 := [33023,26423,24767,18793,16381] ++ hL356
set_option maxHeartbeats 0 in
theorem c267 : windowCertificate [(x266, y266, 131071)] x267 y267 52729 = true := by
  decide +kernel
theorem d267 (C : Ctx P m) : St P x267 y267 52729 → False := by
  apply ofCertificate C c267 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d266 C

def x268 := [16381] ++ hL162
def y268 := [53147,39551,33023,29663,26573,26423,24767,18793] ++ hL386
set_option maxHeartbeats 0 in
theorem c268 : windowCertificate [] x268 y268 65521 = true := by
  decide +kernel
theorem d268 (C : Ctx P m) : St P x268 y268 65521 → False := by
  apply ofCertificate C c268 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x269 := [2113471,524287,131071,33023] ++ hL190
def y269 := [54001663,40496303,36077567,18036581,16907767,16777183,14515583,6749383,4194271,3145721,1209631,1048573,1048447,907223,792551,786431,262111,210943,196583,150343,112757,79103,39551] ++ hL441
set_option maxHeartbeats 0 in
theorem c269 : windowCertificate [] x269 y269 33815521 = true := by
  decide +kernel
theorem d269 (C : Ctx P m) : St P x269 y269 33815521 → False := by
  apply ofCertificate C c269 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x270 := [524287,131071,33023] ++ hL190
def y270 := [1209631,1048573,1048447,907223,792551,786431,262111,210943,196583,150343,112757,79103,39551] ++ hL441
set_option maxHeartbeats 0 in
theorem c270 : windowCertificate [(x269, y269, 33815521)] x270 y270 2097145 = true := by
  decide +kernel
theorem d270 (C : Ctx P m) : St P x270 y270 2097145 → False := by
  apply ofCertificate C c270 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d269 C

def x271 := [524287,150343,33023] ++ hL190
def y271 := [1048573,1048447,907223,792551,786431,262111,210943,196583,131071,112757,79103,39551] ++ hL441
set_option maxHeartbeats 0 in
theorem c271 : windowCertificate [] x271 y271 1048573 = true := by
  decide +kernel
theorem d271 (C : Ctx P m) : St P x271 y271 1048573 → False := by
  apply ofCertificate C c271 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x272 := [150343,33023] ++ hL190
def y272 := [262111,210943,196583,131071,112757,79103,39551] ++ hL441
set_option maxHeartbeats 0 in
theorem c272 : windowCertificate [(x271, y271, 1048573)] x272 y272 300685 = true := by
  decide +kernel
theorem d272 (C : Ctx P m) : St P x272 y272 300685 → False := by
  apply ofCertificate C c272 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d271 C

def x273 := [33023] ++ hL190
def y273 := [112757,79103,39551] ++ hL441
set_option maxHeartbeats 0 in
theorem c273 : windowCertificate [(x270, y270, 2097145), (x272, y272, 300685)] x273 y273 66045 = true := by
  decide +kernel
theorem d273 (C : Ctx P m) : St P x273 y273 66045 → False := by
  apply ofCertificate C c273 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d270 C
  · exact d272 C

def x274 := [39551] ++ hL190
def y274 := [131071,112757,66047] ++ hL449
set_option maxHeartbeats 0 in
theorem c274 : windowCertificate [] x274 y274 79101 = true := by
  decide +kernel
theorem d274 (C : Ctx P m) : St P x274 y274 79101 → False := by
  apply ofCertificate C c274 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x275 := [150343,131071,53147] ++ hL190
def y275 := [212587,196583,112757,39551] ++ hL449
set_option maxHeartbeats 0 in
theorem c275 : windowCertificate [] x275 y275 150343 = true := by
  decide +kernel
theorem d275 (C : Ctx P m) : St P x275 y275 150343 → False := by
  apply ofCertificate C c275 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x276 := [53147] ++ hL190
def y276 := [112757,39551] ++ hL449
set_option maxHeartbeats 0 in
theorem c276 : windowCertificate [(x275, y275, 150343)] x276 y276 106293 = true := by
  decide +kernel
theorem d276 (C : Ctx P m) : St P x276 y276 106293 → False := by
  apply ofCertificate C c276 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d275 C

def x277 := [150343,131071,66047] ++ hL190
def y277 := [196583,112757,79103,53147,39551] ++ hL449
set_option maxHeartbeats 0 in
theorem c277 : windowCertificate [] x277 y277 150343 = true := by
  decide +kernel
theorem d277 (C : Ctx P m) : St P x277 y277 150343 → False := by
  apply ofCertificate C c277 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x278 := [79103] ++ hL190
def y278 := [112757,73727,66047,53147,39551] ++ hL449
set_option maxHeartbeats 0 in
theorem c278 : windowCertificate [] x278 y278 79103 = true := by
  decide +kernel
theorem d278 (C : Ctx P m) : St P x278 y278 79103 → False := by
  apply ofCertificate C c278 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x279 := [150343,131071] ++ hL190
def y279 := [196583,112757,79103,73727,66047,53147,39551] ++ hL449
set_option maxHeartbeats 0 in
theorem c279 : windowCertificate [] x279 y279 150343 = true := by
  decide +kernel
theorem d279 (C : Ctx P m) : St P x279 y279 150343 → False := by
  apply ofCertificate C c279 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x280 := hL190
def y280 := [112757,79103,73727,66047,53147,39551] ++ hL449
set_option maxHeartbeats 0 in
theorem c280 : windowCertificate [(x279, y279, 150343)] x280 y280 75169 = true := by
  decide +kernel
theorem d280 (C : Ctx P m) : St P x280 y280 75169 → False := by
  apply ofCertificate C c280 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d279 C

def x281 := hL190
def y281 := [53147,39551] ++ hL449
set_option maxHeartbeats 0 in
theorem c281 : windowCertificate [(x277, y277, 150343), (x278, y278, 79103), (x280, y280, 75169)] x281 y281 37585 = true := by
  decide +kernel
theorem d281 (C : Ctx P m) : St P x281 y281 37585 → False := by
  apply ofCertificate C c281 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d277 C
  · exact d278 C
  · exact d280 C

def x282 := hL162
def y282 := hL399
set_option maxHeartbeats 0 in
theorem c282 : windowCertificate [(x273, y273, 66045), (x274, y274, 79101), (x276, y276, 106293), (x281, y281, 37585)] x282 y282 18793 = true := by
  decide +kernel
theorem d282 (C : Ctx P m) : St P x282 y282 18793 → False := by
  apply ofCertificate C c282 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d273 C
  · exact d274 C
  · exact d276 C
  · exact d281 C

def x283 := hL162
def y283 := hL341
set_option maxHeartbeats 0 in
theorem c283 : windowCertificate [(x255, y255, 2097121), (x260, y260, 187873), (x267, y267, 52729), (x268, y268, 65521), (x282, y282, 18793)] x283 y283 9397 = true := by
  decide +kernel
theorem d283 (C : Ctx P m) : St P x283 y283 9397 → False := by
  apply ofCertificate C c283 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d255 C
  · exact d260 C
  · exact d267 C
  · exact d268 C
  · exact d282 C

def x284 := [16777183,4194271,524287,262111,131071,11743,9887] ++ hL134
def y284 := [115482623,100663097,100650623,90166183,81627071,57741311,49938431,33554167,20406767,19396213,16776191,16158367,14435327,11184127,10124287,8454143,5213891,4849367,3145721,2097023,1700563,1048573,786431,780287,699007,563663,528383,524221,451103,404113,305471,262127,237287,196583,195071,131063,76367,70457,66047,48767,38183,37591,33023,16381,14207] ++ hL338
set_option maxHeartbeats 0 in
theorem c284 : windowCertificate [] x284 y284 134217457 = true := by
  decide +kernel
theorem d284 (C : Ctx P m) : St P x284 y284 134217457 → False := by
  apply ofCertificate C c284 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x285 := [524287,262111,131071,11743,9887] ++ hL134
def y285 := [8454143,5213891,4849367,4194271,3145721,2097023,1700563,1048573,786431,780287,699007,563663,528383,524221,451103,404113,305471,262127,237287,196583,195071,131063,76367,70457,66047,48767,38183,37591,33023,16381,14207] ++ hL338
set_option maxHeartbeats 0 in
theorem c285 : windowCertificate [] x285 y285 8388577 = true := by
  decide +kernel
theorem d285 (C : Ctx P m) : St P x285 y285 8388577 → False := by
  apply ofCertificate C c285 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x286 := [524287,262111,131071,11743,9887] ++ hL134
def y286 := [1048573,786431,780287,699007,563663,528383,524221,451103,404113,305471,262127,237287,196583,195071,131063,76367,70457,66047,48767,38183,37591,33023,16381,14207] ++ hL338
set_option maxHeartbeats 0 in
theorem c286 : windowCertificate [(x284, y284, 134217457), (x285, y285, 8388577)] x286 y286 1048573 = true := by
  decide +kernel
theorem d286 (C : Ctx P m) : St P x286 y286 1048573 → False := by
  apply ofCertificate C c286 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d284 C
  · exact d285 C

def x287 := [131071,11743,9887] ++ hL134
def y287 := [451103,404113,305471,262127,262111,237287,196583,195071,131063,76367,70457,66047,48767,38183,37591,33023,16381,14207] ++ hL338
set_option maxHeartbeats 0 in
theorem c287 : windowCertificate [] x287 y287 524281 = true := by
  decide +kernel
theorem d287 (C : Ctx P m) : St P x287 y287 524281 → False := by
  apply ofCertificate C c287 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x288 := [131071,11743,9887] ++ hL134
def y288 := [237287,196583,195071,131063,76367,70457,66047,48767,38183,37591,33023,16381,14207] ++ hL338
set_option maxHeartbeats 0 in
theorem c288 : windowCertificate [(x286, y286, 1048573), (x287, y287, 524281)] x288 y288 131071 = true := by
  decide +kernel
theorem d288 (C : Ctx P m) : St P x288 y288 131071 → False := by
  apply ofCertificate C c288 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d286 C
  · exact d287 C

def x289 := [524287,131071,37591,16381,9887] ++ hL134
def y289 := [786431,757487,528383,504991,393143,237287,75181,66047,33023,14207,11743] ++ hL338
set_option maxHeartbeats 0 in
theorem c289 : windowCertificate [] x289 y289 1048573 = true := by
  decide +kernel
theorem d289 (C : Ctx P m) : St P x289 y289 1048573 → False := by
  apply ofCertificate C c289 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x290 := [9887] ++ hL134
def y290 := hL338
set_option maxHeartbeats 0 in
theorem c290 : windowCertificate [(x288, y288, 131071), (x289, y289, 1048573)] x290 y290 9887 = true := by
  decide +kernel
theorem d290 (C : Ctx P m) : St P x290 y290 9887 → False := by
  apply ofCertificate C c290 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d288 C
  · exact d289 C

def x291 := [2113471,131071,33023] ++ hL186
def y291 := [1048447,792551,786431,780287,563663,524287,451103,316391,262111,196583,195071,70457,48767,37591] ++ hL410
set_option maxHeartbeats 0 in
theorem c291 : windowCertificate [] x291 y291 2113471 = true := by
  decide +kernel
theorem d291 (C : Ctx P m) : St P x291 y291 2113471 → False := by
  apply ofCertificate C c291 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x292 := [262111,33023] ++ hL186
def y292 := [451103,316391,196583,195071,131071,70457,48767,37591] ++ hL410
set_option maxHeartbeats 0 in
theorem c292 : windowCertificate [] x292 y292 524221 = true := by
  decide +kernel
theorem d292 (C : Ctx P m) : St P x292 y292 524221 → False := by
  apply ofCertificate C c292 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x293 := [563663,524287,131071,37591] ++ hL186
def y293 := [786431,528383,316391,294911,262111,211373,196583,75181,73727,70457,66047] ++ hL422
set_option maxHeartbeats 0 in
theorem c293 : windowCertificate [] x293 y293 563663 = true := by
  decide +kernel
theorem d293 (C : Ctx P m) : St P x293 y293 563663 → False := by
  apply ofCertificate C c293 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x294 := [786431,524287,131071,37591] ++ hL186
def y294 := [589751,563663,528383,316391,294911,262111,211373,196583,75181,73727,70457,66047] ++ hL422
set_option maxHeartbeats 0 in
theorem c294 : windowCertificate [] x294 y294 786431 = true := by
  decide +kernel
theorem d294 (C : Ctx P m) : St P x294 y294 786431 → False := by
  apply ofCertificate C c294 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x295 := [4194271,2096893,1048573,1048447,524287,131071,37591] ++ hL186
def y295 := [6291437,5413103,4811647,4534951,3401213,786431,589751,563663,528383,316391,294911,262111,211373,196583,75181,73727,70457,66047] ++ hL422
set_option maxHeartbeats 0 in
theorem c295 : windowCertificate [] x295 y295 4194271 = true := by
  decide +kernel
theorem d295 (C : Ctx P m) : St P x295 y295 4194271 → False := by
  apply ofCertificate C c295 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x296 := [1048573,1048447,524287,131071,37591] ++ hL186
def y296 := [786431,589751,563663,528383,316391,294911,262111,211373,196583,75181,73727,70457,66047] ++ hL422
set_option maxHeartbeats 0 in
theorem c296 : windowCertificate [(x295, y295, 4194271)] x296 y296 1048573 = true := by
  decide +kernel
theorem d296 (C : Ctx P m) : St P x296 y296 1048573 → False := by
  apply ofCertificate C c296 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d295 C

def x297 := [1048447,524287,131071,37591] ++ hL186
def y297 := [1048573,786431,589751,563663,528383,316391,294911,262111,211373,196583,75181,73727,70457,66047] ++ hL422
set_option maxHeartbeats 0 in
theorem c297 : windowCertificate [] x297 y297 2096893 = true := by
  decide +kernel
theorem d297 (C : Ctx P m) : St P x297 y297 2096893 → False := by
  apply ofCertificate C c297 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x298 := [131071,37591] ++ hL186
def y298 := [316391,294911,262111,211373,196583,75181,73727,70457,66047] ++ hL422
set_option maxHeartbeats 0 in
theorem c298 : windowCertificate [(x293, y293, 563663), (x294, y294, 786431), (x296, y296, 1048573), (x297, y297, 2096893)] x298 y298 524281 = true := by
  decide +kernel
theorem d298 (C : Ctx P m) : St P x298 y298 524281 → False := by
  apply ofCertificate C c298 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d293 C
  · exact d294 C
  · exact d296 C
  · exact d297 C

def x299 := [37591] ++ hL186
def y299 := [75181,73727,70457,66047] ++ hL422
set_option maxHeartbeats 0 in
theorem c299 : windowCertificate [(x298, y298, 524281)] x299 y299 75181 = true := by
  decide +kernel
theorem d299 (C : Ctx P m) : St P x299 y299 75181 → False := by
  apply ofCertificate C c299 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d298 C

def x300 := hL186
def y300 := [131063,98297,85247,76367,73727,70457,66047,48767,38183,37591] ++ hL422
set_option maxHeartbeats 0 in
theorem c300 : windowCertificate [] x300 y300 105457 = true := by
  decide +kernel
theorem d300 (C : Ctx P m) : St P x300 y300 105457 → False := by
  apply ofCertificate C c300 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x301 := hL186
def y301 := [66047,48767,38183,37591] ++ hL422
set_option maxHeartbeats 0 in
theorem c301 : windowCertificate [(x300, y300, 105457)] x301 y301 52729 = true := by
  decide +kernel
theorem d301 (C : Ctx P m) : St P x301 y301 52729 → False := by
  apply ofCertificate C c301 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d300 C

def x302 := hL186
def y302 := [38183,37591] ++ hL422
set_option maxHeartbeats 0 in
theorem c302 : windowCertificate [(x301, y301, 52729)] x302 y302 26365 = true := by
  decide +kernel
theorem d302 (C : Ctx P m) : St P x302 y302 26365 → False := by
  apply ofCertificate C c302 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d301 C

def x303 := hL186
def y303 := hL410
set_option maxHeartbeats 0 in
theorem c303 : windowCertificate [(x291, y291, 2113471), (x292, y292, 524221), (x299, y299, 75181), (x302, y302, 26365)] x303 y303 26365 = true := by
  decide +kernel
theorem d303 (C : Ctx P m) : St P x303 y303 26365 → False := by
  apply ofCertificate C c303 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d291 C
  · exact d292 C
  · exact d299 C
  · exact d302 C

def x304 := [56827,14207] ++ hL164
def y304 := [131063,79103,70457,66047,53147,48767,39551,33023,26573,26161,16381] ++ hL369
set_option maxHeartbeats 0 in
theorem c304 : windowCertificate [] x304 y304 113653 = true := by
  decide +kernel
theorem d304 (C : Ctx P m) : St P x304 y304 113653 → False := by
  apply ofCertificate C c304 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x305 := [14207] ++ hL164
def y305 := [16381] ++ hL369
set_option maxHeartbeats 0 in
theorem c305 : windowCertificate [(x304, y304, 113653)] x305 y305 14207 = true := by
  decide +kernel
theorem d305 (C : Ctx P m) : St P x305 y305 14207 → False := by
  apply ofCertificate C c305 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d304 C

def x306 := [70457] ++ hL208
def y306 := [79103,75181] ++ hL467
set_option maxHeartbeats 0 in
theorem c306 : windowCertificate [] x306 y306 70457 = true := by
  decide +kernel
theorem d306 (C : Ctx P m) : St P x306 y306 70457 → False := by
  apply ofCertificate C c306 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x307 := [210943,131071,75181] ++ hL208
def y307 := [786431,563663,528383,524287,393143,294911,211373,79103,73727,70457] ++ hL467
set_option maxHeartbeats 0 in
theorem c307 : windowCertificate [] x307 y307 843769 = true := by
  decide +kernel
theorem d307 (C : Ctx P m) : St P x307 y307 843769 → False := by
  apply ofCertificate C c307 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x308 := [524287,393143,131071,75181] ++ hL208
def y308 := [786431,566911,563663,528383,294911,211373,210943,79103,73727,70457] ++ hL467
set_option maxHeartbeats 0 in
theorem c308 : windowCertificate [] x308 y308 1048573 = true := by
  decide +kernel
theorem d308 (C : Ctx P m) : St P x308 y308 1048573 → False := by
  apply ofCertificate C c308 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x309 := [4811581,2405791,566911,563663,524287,131071,75181] ++ hL208
def y309 := [4194271,3145721,1048573,786431,528383,393143,294911,211373,210943,79103,73727,70457] ++ hL467
set_option maxHeartbeats 0 in
theorem c309 : windowCertificate [] x309 y309 9623161 = true := by
  decide +kernel
theorem d309 (C : Ctx P m) : St P x309 y309 9623161 → False := by
  apply ofCertificate C c309 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x310 := [563663,524287,131071,75181] ++ hL208
def y310 := [528383,393143,294911,211373,210943,79103,73727,70457] ++ hL467
set_option maxHeartbeats 0 in
theorem c310 : windowCertificate [(x309, y309, 9623161)] x310 y310 563663 = true := by
  decide +kernel
theorem d310 (C : Ctx P m) : St P x310 y310 563663 → False := by
  apply ofCertificate C c310 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d309 C

def x311 := [524287,131071,75181] ++ hL208
def y311 := [566911,563663,528383,393143,294911,211373,210943,79103,73727,70457] ++ hL467
set_option maxHeartbeats 0 in
theorem c311 : windowCertificate [] x311 y311 524287 = true := by
  decide +kernel
theorem d311 (C : Ctx P m) : St P x311 y311 524287 → False := by
  apply ofCertificate C c311 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x312 := [524287,131071,75181] ++ hL208
def y312 := [393143,294911,211373,210943,79103,73727,70457] ++ hL467
set_option maxHeartbeats 0 in
theorem c312 : windowCertificate [(x310, y310, 563663), (x311, y311, 524287)] x312 y312 524287 = true := by
  decide +kernel
theorem d312 (C : Ctx P m) : St P x312 y312 524287 → False := by
  apply ofCertificate C c312 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d310 C
  · exact d311 C

def x313 := [75181] ++ hL208
def y313 := [79103,73727,70457] ++ hL467
set_option maxHeartbeats 0 in
theorem c313 : windowCertificate [(x307, y307, 843769), (x308, y308, 1048573), (x312, y312, 524287)] x313 y313 75181 = true := by
  decide +kernel
theorem d313 (C : Ctx P m) : St P x313 y313 75181 → False := by
  apply ofCertificate C c313 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d307 C
  · exact d308 C
  · exact d312 C

def x314 := hL208
def y314 := hL465
set_option maxHeartbeats 0 in
theorem c314 : windowCertificate [(x306, y306, 70457), (x313, y313, 75181)] x314 y314 37591 = true := by
  decide +kernel
theorem d314 (C : Ctx P m) : St P x314 y314 37591 → False := by
  apply ofCertificate C c314 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d306 C
  · exact d313 C

def x315 := hL189
def y315 := [68597,66047,53147,48767,39551,38183,37591] ++ hL454
set_option maxHeartbeats 0 in
theorem c315 : windowCertificate [] x315 y315 65521 = true := by
  decide +kernel
theorem d315 (C : Ctx P m) : St P x315 y315 65521 → False := by
  apply ofCertificate C c315 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x316 := hL189
def y316 := hL454
set_option maxHeartbeats 0 in
theorem c316 : windowCertificate [(x314, y314, 37591), (x315, y315, 65521)] x316 y316 32761 = true := by
  decide +kernel
theorem d316 (C : Ctx P m) : St P x316 y316 32761 → False := by
  apply ofCertificate C c316 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d314 C
  · exact d315 C

def x317 := hL189
def y317 := hL419
set_option maxHeartbeats 0 in
theorem c317 : windowCertificate [(x316, y316, 32761)] x317 y317 16381 = true := by
  decide +kernel
theorem d317 (C : Ctx P m) : St P x317 y317 16381 → False := by
  apply ofCertificate C c317 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d316 C

def x318 := hL164
def y318 := [29663,26573,26161,24767,18287,16381] ++ hL395
set_option maxHeartbeats 0 in
theorem c318 : windowCertificate [] x318 y318 23485 = true := by
  decide +kernel
theorem d318 (C : Ctx P m) : St P x318 y318 23485 → False := by
  apply ofCertificate C c318 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x319 := hL164
def y319 := [24767,18287,16381] ++ hL395
set_option maxHeartbeats 0 in
theorem c319 : windowCertificate [(x318, y318, 23485)] x319 y319 23485 = true := by
  decide +kernel
theorem d319 (C : Ctx P m) : St P x319 y319 23485 → False := by
  apply ofCertificate C c319 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d318 C

def x320 := [37591,16381,13183] ++ hL134
def y320 := [33023,26423,24767,18287,14207] ++ hL367
set_option maxHeartbeats 0 in
theorem c320 : windowCertificate [] x320 y320 37591 = true := by
  decide +kernel
theorem d320 (C : Ctx P m) : St P x320 y320 37591 → False := by
  apply ofCertificate C c320 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x321 := [13183] ++ hL134
def y321 := [14207] ++ hL367
set_option maxHeartbeats 0 in
theorem c321 : windowCertificate [(x320, y320, 37591)] x321 y321 13183 = true := by
  decide +kernel
theorem d321 (C : Ctx P m) : St P x321 y321 13183 → False := by
  apply ofCertificate C c321 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d320 C

def x322 := [909247,524287,131071,52321,26161,16381,14207] ++ hL134
def y322 := [1674271,1048573,786431,757487,528383,504991,393143,170483,66047,56827,33023,13183] ++ hL367
set_option maxHeartbeats 0 in
theorem c322 : windowCertificate [] x322 y322 1818493 = true := by
  decide +kernel
theorem d322 (C : Ctx P m) : St P x322 y322 1818493 → False := by
  apply ofCertificate C c322 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x323 := [4194271,3636991,1048573,524287,131071,52321,26161,16381,14207] ++ hL134
def y323 := [6291437,6059903,4226297,2511407,2019967,1674271,909247,786431,757487,528383,504991,393143,170483,66047,56827,33023,13183] ++ hL367
set_option maxHeartbeats 0 in
theorem c323 : windowCertificate [] x323 y323 4194271 = true := by
  decide +kernel
theorem d323 (C : Ctx P m) : St P x323 y323 4194271 → False := by
  apply ofCertificate C c323 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x324 := [524287,131071,52321,26161,16381,14207] ++ hL134
def y324 := [909247,786431,757487,528383,504991,393143,170483,66047,56827,33023,13183] ++ hL367
set_option maxHeartbeats 0 in
theorem c324 : windowCertificate [(x323, y323, 4194271)] x324 y324 1048573 = true := by
  decide +kernel
theorem d324 (C : Ctx P m) : St P x324 y324 1048573 → False := by
  apply ofCertificate C c324 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d323 C

def x325 := [26161,16381,14207] ++ hL134
def y325 := [33023,13183] ++ hL367
set_option maxHeartbeats 0 in
theorem c325 : windowCertificate [(x322, y322, 1818493), (x324, y324, 1048573)] x325 y325 52321 = true := by
  decide +kernel
theorem d325 (C : Ctx P m) : St P x325 y325 52321 → False := by
  apply ofCertificate C c325 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d322 C
  · exact d324 C

def x326 := [16381] ++ hL134
def y326 := [24767,18287,14831,14207,13183] ++ hL367
set_option maxHeartbeats 0 in
theorem c326 : windowCertificate [] x326 y326 16381 = true := by
  decide +kernel
theorem d326 (C : Ctx P m) : St P x326 y326 16381 → False := by
  apply ofCertificate C c326 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x327 := hL134
def y327 := hL367
set_option maxHeartbeats 0 in
theorem c327 : windowCertificate [(x321, y321, 13183), (x325, y325, 52321), (x326, y326, 16381)] x327 y327 8191 = true := by
  decide +kernel
theorem d327 (C : Ctx P m) : St P x327 y327 8191 → False := by
  apply ofCertificate C c327 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d321 C
  · exact d325 C
  · exact d326 C

def x328 := [35227,18793,9397,8807] ++ hL90
def y328 := [112757,79103,66047,53147,39551,33023,26573,13183,9887,8191] ++ hL314
set_option maxHeartbeats 0 in
theorem c328 : windowCertificate [] x328 y328 70453 = true := by
  decide +kernel
theorem d328 (C : Ctx P m) : St P x328 y328 70453 → False := by
  apply ofCertificate C c328 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x329 := [9397] ++ hL90
def y329 := [9887,8807,8191] ++ hL314
set_option maxHeartbeats 0 in
theorem c329 : windowCertificate [] x329 y329 9397 = true := by
  decide +kernel
theorem d329 (C : Ctx P m) : St P x329 y329 9397 → False := by
  apply ofCertificate C c329 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x330 := hL90
def y330 := [8807,8191] ++ hL314
set_option maxHeartbeats 0 in
theorem c330 : windowCertificate [(x329, y329, 9397)] x330 y330 5857 = true := by
  decide +kernel
theorem d330 (C : Ctx P m) : St P x330 y330 5857 → False := by
  apply ofCertificate C c330 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d329 C

def x331 := hL90
def y331 := hL314
set_option maxHeartbeats 0 in
theorem c331 : windowCertificate [(x246, y246, 524287), (x247, y247, 524281), (x248, y248, 210913), (x254, y254, 17613), (x283, y283, 9397), (x290, y290, 9887), (x303, y303, 26365), (x305, y305, 14207), (x317, y317, 16381), (x319, y319, 23485), (x327, y327, 8191), (x328, y328, 70453), (x330, y330, 5857)] x331 y331 5857 = true := by
  decide +kernel
theorem d331 (C : Ctx P m) : St P x331 y331 5857 → False := by
  apply ofCertificate C c331 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d246 C
  · exact d247 C
  · exact d248 C
  · exact d254 C
  · exact d283 C
  · exact d290 C
  · exact d303 C
  · exact d305 C
  · exact d317 C
  · exact d319 C
  · exact d327 C
  · exact d328 C
  · exact d330 C

def x332 := [26161,25447,3181] ++ hL92
def y332 := [36767,35327,13183,9887,8831,8191,6361,6143,4943] ++ hL263
set_option maxHeartbeats 0 in
theorem c332 : windowCertificate [] x332 y332 26161 = true := by
  decide +kernel
theorem d332 (C : Ctx P m) : St P x332 y332 26161 → False := by
  apply ofCertificate C c332 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x333 := [3181] ++ hL92
def y333 := [9887,8831,8191,6361,6143,4943] ++ hL263
set_option maxHeartbeats 0 in
theorem c333 : windowCertificate [(x332, y332, 26161)] x333 y333 12721 = true := by
  decide +kernel
theorem d333 (C : Ctx P m) : St P x333 y333 12721 → False := by
  apply ofCertificate C c333 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d332 C

def x334 := [210943,131071,94207] ++ hL184
def y334 := [225527,196583,132071,98047] ++ hL437
set_option maxHeartbeats 0 in
theorem c334 : windowCertificate [] x334 y334 210943 = true := by
  decide +kernel
theorem d334 (C : Ctx P m) : St P x334 y334 210943 → False := by
  apply ofCertificate C c334 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x335 := [1048573,524287,262111,131071,94207] ++ hL184
def y335 := [2260967,1935781,1568767,786431,565241,524221,225527,210943,196583,132071,98047] ++ hL437
set_option maxHeartbeats 0 in
theorem c335 : windowCertificate [] x335 y335 2097145 = true := by
  decide +kernel
theorem d335 (C : Ctx P m) : St P x335 y335 2097145 → False := by
  apply ofCertificate C c335 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x336 := [524287,262111,131071,94207] ++ hL184
def y336 := [1048573,786431,565241,524221,225527,210943,196583,132071,98047] ++ hL437
set_option maxHeartbeats 0 in
theorem c336 : windowCertificate [] x336 y336 1048573 = true := by
  decide +kernel
theorem d336 (C : Ctx P m) : St P x336 y336 1048573 → False := by
  apply ofCertificate C c336 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x337 := [524287,131071,94207] ++ hL184
def y337 := [786431,565241,262111,225527,210943,196583,132071,98047] ++ hL437
set_option maxHeartbeats 0 in
theorem c337 : windowCertificate [] x337 y337 524287 = true := by
  decide +kernel
theorem d337 (C : Ctx P m) : St P x337 y337 524287 → False := by
  apply ofCertificate C c337 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x338 := [94207] ++ hL184
def y338 := [98047] ++ hL437
set_option maxHeartbeats 0 in
theorem c338 : windowCertificate [(x334, y334, 210943), (x335, y335, 2097145), (x336, y336, 1048573), (x337, y337, 524287)] x338 y338 94207 = true := by
  decide +kernel
theorem d338 (C : Ctx P m) : St P x338 y338 94207 → False := by
  apply ofCertificate C c338 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d334 C
  · exact d335 C
  · exact d336 C
  · exact d337 C

def x339 := [262111,131071,98047] ++ hL184
def y339 := [454847,225527,210943,196583,141311,132071,94207] ++ hL437
set_option maxHeartbeats 0 in
theorem c339 : windowCertificate [] x339 y339 524221 = true := by
  decide +kernel
theorem d339 (C : Ctx P m) : St P x339 y339 524221 → False := by
  apply ofCertificate C c339 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x340 := [131071,98047] ++ hL184
def y340 := [196583,141311,132071,94207] ++ hL437
set_option maxHeartbeats 0 in
theorem c340 : windowCertificate [(x339, y339, 524221)] x340 y340 131071 = true := by
  decide +kernel
theorem d340 (C : Ctx P m) : St P x340 y340 131071 → False := by
  apply ofCertificate C c340 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d339 C

def x341 := [131071] ++ hL184
def y341 := [196583,141311,132071,98047,94207] ++ hL437
set_option maxHeartbeats 0 in
theorem c341 : windowCertificate [] x341 y341 131071 = true := by
  decide +kernel
theorem d341 (C : Ctx P m) : St P x341 y341 131071 → False := by
  apply ofCertificate C c341 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x342 := hL184
def y342 := hL437
set_option maxHeartbeats 0 in
theorem c342 : windowCertificate [(x338, y338, 94207), (x340, y340, 131071), (x341, y341, 131071)] x342 y342 75169 = true := by
  decide +kernel
theorem d342 (C : Ctx P m) : St P x342 y342 75169 → False := by
  apply ofCertificate C c342 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d338 C
  · exact d340 C
  · exact d341 C

def x343 := [94207] ++ hL225
def y343 := [131071,98047] ++ hL433
set_option maxHeartbeats 0 in
theorem c343 : windowCertificate [] x343 y343 94207 = true := by
  decide +kernel
theorem d343 (C : Ctx P m) : St P x343 y343 94207 → False := by
  apply ofCertificate C c343 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x344 := [4194271,2405791,524287,524221,262111,131071] ++ hL225
def y344 := [14554031,9043967,4811581,3638507,3145721,2025103,1568767,1518827,1048573,786431,565247,316391,281887,196583,141311,132071,98047] ++ hL443
set_option maxHeartbeats 0 in
theorem c344 : windowCertificate [] x344 y344 16777081 = true := by
  decide +kernel
theorem d344 (C : Ctx P m) : St P x344 y344 16777081 → False := by
  apply ofCertificate C c344 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x345 := [9623161,4811581,2405791,524287,524221,262111,131071] ++ hL225
def y345 := [48228331,36175871,33810431,33722383,25100287,18040831,16777183,14554031,12058531,9043967,4194271,3638507,3145721,2025103,1568767,1518827,1048573,786431,565247,316391,281887,196583,141311,132071,98047] ++ hL443
set_option maxHeartbeats 0 in
theorem c345 : windowCertificate [] x345 y345 38492641 = true := by
  decide +kernel
theorem d345 (C : Ctx P m) : St P x345 y345 38492641 → False := by
  apply ofCertificate C c345 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x346 := [16777183,4811581,2405791,524287,524221,262111,131071] ++ hL225
def y346 := [14554031,12058531,9623161,9043967,4194271,3638507,3145721,2025103,1568767,1518827,1048573,786431,565247,316391,281887,196583,141311,132071,98047] ++ hL443
set_option maxHeartbeats 0 in
theorem c346 : windowCertificate [] x346 y346 16777183 = true := by
  decide +kernel
theorem d346 (C : Ctx P m) : St P x346 y346 16777183 → False := by
  apply ofCertificate C c346 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x347 := [524287,524221,262111,131071] ++ hL225
def y347 := [2025103,1568767,1518827,1048573,786431,565247,316391,281887,196583,141311,132071,98047] ++ hL443
set_option maxHeartbeats 0 in
theorem c347 : windowCertificate [(x344, y344, 16777081), (x345, y345, 38492641), (x346, y346, 16777183)] x347 y347 2097145 = true := by
  decide +kernel
theorem d347 (C : Ctx P m) : St P x347 y347 2097145 → False := by
  apply ofCertificate C c347 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d344 C
  · exact d345 C
  · exact d346 C

def x348 := [524221,262111,131071] ++ hL225
def y348 := [316391,281887,196583,141311,132071,98047] ++ hL443
set_option maxHeartbeats 0 in
theorem c348 : windowCertificate [(x347, y347, 2097145)] x348 y348 524221 = true := by
  decide +kernel
theorem d348 (C : Ctx P m) : St P x348 y348 524221 → False := by
  apply ofCertificate C c348 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d347 C

def x349 := [524287,262111,131071] ++ hL225
def y349 := [786431,565247,524221,316391,281887,196583,141311,132071,98047] ++ hL443
set_option maxHeartbeats 0 in
theorem c349 : windowCertificate [] x349 y349 1048573 = true := by
  decide +kernel
theorem d349 (C : Ctx P m) : St P x349 y349 1048573 → False := by
  apply ofCertificate C c349 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x350 := [131071] ++ hL225
def y350 := [262111,196583,141311,132071,98047] ++ hL443
set_option maxHeartbeats 0 in
theorem c350 : windowCertificate [] x350 y350 262141 = true := by
  decide +kernel
theorem d350 (C : Ctx P m) : St P x350 y350 262141 → False := by
  apply ofCertificate C c350 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x351 := hL225
def y351 := hL443
set_option maxHeartbeats 0 in
theorem c351 : windowCertificate [(x348, y348, 524221), (x349, y349, 1048573), (x350, y350, 262141)] x351 y351 75181 = true := by
  decide +kernel
theorem d351 (C : Ctx P m) : St P x351 y351 75181 → False := by
  apply ofCertificate C c351 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d348 C
  · exact d349 C
  · exact d350 C

def x352 := hL207
def y352 := [75181] ++ hL433
set_option maxHeartbeats 0 in
theorem c352 : windowCertificate [] x352 y352 75181 = true := by
  decide +kernel
theorem d352 (C : Ctx P m) : St P x352 y352 75181 → False := by
  apply ofCertificate C c352 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x353 := [1568767,524287,94207] ++ hL224
def y353 := [4886663,3145721,2511407,2260967,1674271,1048573,906943,786431,565241,407221,393143,340103,132071,131071,98047] ++ hL434
set_option maxHeartbeats 0 in
theorem c353 : windowCertificate [] x353 y353 6275065 = true := by
  decide +kernel
theorem d353 (C : Ctx P m) : St P x353 y353 6275065 → False := by
  apply ofCertificate C c353 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x354 := [94207] ++ hL224
def y354 := [393143,340103,132071,131071,98047] ++ hL434
set_option maxHeartbeats 0 in
theorem c354 : windowCertificate [(x353, y353, 6275065)] x354 y354 376825 = true := by
  decide +kernel
theorem d354 (C : Ctx P m) : St P x354 y354 376825 → False := by
  apply ofCertificate C c354 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d353 C

def x355 := [98047] ++ hL224
def y355 := [407221,393143,141311,132071,131071] ++ hL444
set_option maxHeartbeats 0 in
theorem c355 : windowCertificate [] x355 y355 392185 = true := by
  decide +kernel
theorem d355 (C : Ctx P m) : St P x355 y355 392185 → False := by
  apply ofCertificate C c355 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x356 := [4194271,524287,281887] ++ hL238
def y356 := [23230523,20859637,16777183,6697087,4886663,3145721,2511407,1691321,1674271,1048573,786431,407221,393143] ++ hL462
set_option maxHeartbeats 0 in
theorem c356 : windowCertificate [] x356 y356 16777081 = true := by
  decide +kernel
theorem d356 (C : Ctx P m) : St P x356 y356 16777081 → False := by
  apply ofCertificate C c356 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x357 := [6697087,4194271,1048573,524287,407221] ++ hL238
def y357 := [9773303,9043967,6291437,4813531,2511407,1674271,1568767,786431,565247,393143,340103,281887] ++ hL462
set_option maxHeartbeats 0 in
theorem c357 : windowCertificate [] x357 y357 13394173 = true := by
  decide +kernel
theorem d357 (C : Ctx P m) : St P x357 y357 13394173 → False := by
  apply ofCertificate C c357 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x358 := [19254121,9627061,4813531,1048573,524287,407221] ++ hL238
def y358 := [9773303,6291437,4194271,2511407,1674271,1568767,786431,565247,393143,340103,281887] ++ hL462
set_option maxHeartbeats 0 in
theorem c358 : windowCertificate [] x358 y358 19254121 = true := by
  decide +kernel
theorem d358 (C : Ctx P m) : St P x358 y358 19254121 → False := by
  apply ofCertificate C c358 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x359 := [1048573,524287,407221] ++ hL238
def y359 := [2511407,1674271,1568767,786431,565247,393143,340103,281887] ++ hL462
set_option maxHeartbeats 0 in
theorem c359 : windowCertificate [(x357, y357, 13394173), (x358, y358, 19254121)] x359 y359 2097145 = true := by
  decide +kernel
theorem d359 (C : Ctx P m) : St P x359 y359 2097145 → False := by
  apply ofCertificate C c359 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d357 C
  · exact d358 C

def x360 := [1568767,524287,407221] ++ hL238
def y360 := [3145721,2511407,1674271,1048573,786431,565247,393143,340103,281887] ++ hL462
set_option maxHeartbeats 0 in
theorem c360 : windowCertificate [] x360 y360 3137533 = true := by
  decide +kernel
theorem d360 (C : Ctx P m) : St P x360 y360 3137533 → False := by
  apply ofCertificate C c360 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x361 := [524287,407221] ++ hL238
def y361 := [1048573,786431,565247,393143,340103,281887] ++ hL462
set_option maxHeartbeats 0 in
theorem c361 : windowCertificate [(x360, y360, 3137533)] x361 y361 1048573 = true := by
  decide +kernel
theorem d361 (C : Ctx P m) : St P x361 y361 1048573 → False := by
  apply ofCertificate C c361 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d360 C

def x362 := hL238
def y362 := [407221,393143,340103,281887] ++ hL462
set_option maxHeartbeats 0 in
theorem c362 : windowCertificate [] x362 y362 524281 = true := by
  decide +kernel
theorem d362 (C : Ctx P m) : St P x362 y362 524281 → False := by
  apply ofCertificate C c362 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x363 := hL238
def y363 := hL462
set_option maxHeartbeats 0 in
theorem c363 : windowCertificate [(x356, y356, 16777081), (x359, y359, 2097145), (x361, y361, 1048573), (x362, y362, 524281)] x363 y363 262141 = true := by
  decide +kernel
theorem d363 (C : Ctx P m) : St P x363 y363 262141 → False := by
  apply ofCertificate C c363 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d356 C
  · exact d359 C
  · exact d361 C
  · exact d362 C

def x364 := hL206
def y364 := hL434
set_option maxHeartbeats 0 in
theorem c364 : windowCertificate [(x354, y354, 376825), (x355, y355, 392185), (x363, y363, 262141)] x364 y364 52321 = true := by
  decide +kernel
theorem d364 (C : Ctx P m) : St P x364 y364 52321 → False := by
  apply ofCertificate C c364 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d354 C
  · exact d355 C
  · exact d363 C

def x365 := [16777183,2405791,524287,131071,98047,94207,75181,37591] ++ hL187
def y365 := [1036842241,648015023,602400767,402650111,310506271,100663097,80987663,67108351,54001663,33810431,33548287,18137887,18087743,10123457,9412511,9043871,4811581,4534471,4194271,3145721,2260967,1048573,786431,565241,393143,210943,132071,79103,39551,36767,35327,35051,26161] ++ hL394
set_option maxHeartbeats 0 in
theorem c365 : windowCertificate [] x365 y365 1073739649 = true := by
  decide +kernel
theorem d365 (C : Ctx P m) : St P x365 y365 1073739649 → False := by
  apply ofCertificate C c365 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x366 := [524287,131071,98047,94207,75181,37591] ++ hL187
def y366 := [3145721,2405791,2260967,1048573,786431,565241,393143,210943,132071,79103,39551,36767,35327,35051,26161] ++ hL394
set_option maxHeartbeats 0 in
theorem c366 : windowCertificate [] x366 y366 2097145 = true := by
  decide +kernel
theorem d366 (C : Ctx P m) : St P x366 y366 2097145 → False := by
  apply ofCertificate C c366 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x367 := [131071,98047,94207,75181,37591] ++ hL187
def y367 := [393143,210943,132071,79103,39551,36767,35327,35051,26161] ++ hL394
set_option maxHeartbeats 0 in
theorem c367 : windowCertificate [(x365, y365, 1073739649), (x366, y366, 2097145)] x367 y367 524281 = true := by
  decide +kernel
theorem d367 (C : Ctx P m) : St P x367 y367 524281 → False := by
  apply ofCertificate C c367 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d365 C
  · exact d366 C

def x368 := [37591] ++ hL187
def y368 := [39551,36767,35327,35051,26161] ++ hL394
set_option maxHeartbeats 0 in
theorem c368 : windowCertificate [(x367, y367, 524281)] x368 y368 75181 = true := by
  decide +kernel
theorem d368 (C : Ctx P m) : St P x368 y368 75181 → False := by
  apply ofCertificate C c368 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d367 C

def x369 := hL156
def y369 := hL394
set_option maxHeartbeats 0 in
theorem c369 : windowCertificate [(x364, y364, 52321), (x368, y368, 75181)] x369 y369 16381 = true := by
  decide +kernel
theorem d369 (C : Ctx P m) : St P x369 y369 16381 → False := by
  apply ofCertificate C c369 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d364 C
  · exact d368 C

def x370 := hL156
def y370 := hL327
set_option maxHeartbeats 0 in
theorem c370 : windowCertificate [(x342, y342, 75169), (x343, y343, 94207), (x351, y351, 75181), (x352, y352, 75181), (x369, y369, 16381)] x370 y370 8191 = true := by
  decide +kernel
theorem d370 (C : Ctx P m) : St P x370 y370 8191 → False := by
  apply ofCertificate C c370 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d342 C
  · exact d343 C
  · exact d351 C
  · exact d352 C
  · exact d369 C

def x371 := [524287,150343,131071,18793,13183,9397] ++ hL130
def y371 := [786431,565247,316391,281887,141311,132071,112757,98047,94207,36767,35327,9887,8831,8191] ++ hL313
set_option maxHeartbeats 0 in
theorem c371 : windowCertificate [] x371 y371 1048573 = true := by
  decide +kernel
theorem d371 (C : Ctx P m) : St P x371 y371 1048573 → False := by
  apply ofCertificate C c371 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x372 := [18793,13183,9397] ++ hL130
def y372 := [36767,35327,9887,8831,8191] ++ hL313
set_option maxHeartbeats 0 in
theorem c372 : windowCertificate [(x371, y371, 1048573)] x372 y372 75169 = true := by
  decide +kernel
theorem d372 (C : Ctx P m) : St P x372 y372 75169 → False := by
  apply ofCertificate C c372 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d371 C

def x373 := hL130
def y373 := hL303
set_option maxHeartbeats 0 in
theorem c373 : windowCertificate [(x370, y370, 8191), (x372, y372, 75169)] x373 y373 5503 = true := by
  decide +kernel
theorem d373 (C : Ctx P m) : St P x373 y373 5503 → False := by
  apply ofCertificate C c373 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d370 C
  · exact d372 C

def x374 := [8191,7621] ++ hL92
def y374 := [11867,8831] ++ hL312
set_option maxHeartbeats 0 in
theorem c374 : windowCertificate [] x374 y374 8191 = true := by
  decide +kernel
theorem d374 (C : Ctx P m) : St P x374 y374 8191 → False := by
  apply ofCertificate C c374 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x375 := [18793,15823,13183] ++ hL163
def y375 := [126583,112757,98047,36767,16381] ++ hL368
set_option maxHeartbeats 0 in
theorem c375 : windowCertificate [] x375 y375 75169 = true := by
  decide +kernel
theorem d375 (C : Ctx P m) : St P x375 y375 75169 → False := by
  apply ofCertificate C c375 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x376 := [1568767,524287,150343,131071,18793,16381,13183] ++ hL163
def y376 := [14554031,14432927,12058531,9043967,8454143,6802427,4534951,4226297,4194271,3638507,3401213,3145721,3038207,1202743,1048573,786431,565247,528383,393143,316391,281887,263503,189887,141311,112757,98047,94207,66047,36767,35327,33023,15823] ++ hL368
set_option maxHeartbeats 0 in
theorem c376 : windowCertificate [] x376 y376 12550129 = true := by
  decide +kernel
theorem d376 (C : Ctx P m) : St P x376 y376 12550129 → False := by
  apply ofCertificate C c376 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x377 := [524287,150343,131071,18793,16381,13183] ++ hL163
def y377 := [3638507,3401213,3145721,3038207,1568767,1202743,1048573,786431,565247,528383,393143,316391,281887,263503,189887,141311,112757,98047,94207,66047,36767,35327,33023,15823] ++ hL368
set_option maxHeartbeats 0 in
theorem c377 : windowCertificate [] x377 y377 2097145 = true := by
  decide +kernel
theorem d377 (C : Ctx P m) : St P x377 y377 2097145 → False := by
  apply ofCertificate C c377 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x378 := [18793,16381,13183] ++ hL163
def y378 := [112757,98047,94207,66047,36767,35327,33023,15823] ++ hL368
set_option maxHeartbeats 0 in
theorem c378 : windowCertificate [(x376, y376, 12550129), (x377, y377, 2097145)] x378 y378 75169 = true := by
  decide +kernel
theorem d378 (C : Ctx P m) : St P x378 y378 75169 → False := by
  apply ofCertificate C c378 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d376 C
  · exact d377 C

def x379 := [13183] ++ hL163
def y379 := [15823] ++ hL368
set_option maxHeartbeats 0 in
theorem c379 : windowCertificate [(x378, y378, 75169)] x379 y379 13183 = true := by
  decide +kernel
theorem d379 (C : Ctx P m) : St P x379 y379 13183 → False := by
  apply ofCertificate C c379 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d378 C

def x380 := [98047,18793,16381,15823] ++ hL163
def y380 := [112757,79103,39551,36767,13183] ++ hL368
set_option maxHeartbeats 0 in
theorem c380 : windowCertificate [] x380 y380 98047 = true := by
  decide +kernel
theorem d380 (C : Ctx P m) : St P x380 y380 98047 → False := by
  apply ofCertificate C c380 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x381 := [131071,126583,18793,16381,15823] ++ hL163
def y381 := [112757,98047,79103,39551,36767,13183] ++ hL368
set_option maxHeartbeats 0 in
theorem c381 : windowCertificate [] x381 y381 131071 = true := by
  decide +kernel
theorem d381 (C : Ctx P m) : St P x381 y381 131071 → False := by
  apply ofCertificate C c381 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x382 := [15823] ++ hL163
def y382 := [13183] ++ hL368
set_option maxHeartbeats 0 in
theorem c382 : windowCertificate [(x380, y380, 98047), (x381, y381, 131071)] x382 y382 15823 = true := by
  decide +kernel
theorem d382 (C : Ctx P m) : St P x382 y382 15823 → False := by
  apply ofCertificate C c382 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d380 C
  · exact d381 C

def x383 := hL163
def y383 := hL368
set_option maxHeartbeats 0 in
theorem c383 : windowCertificate [(x375, y375, 75169), (x379, y379, 13183), (x382, y382, 15823)] x383 y383 9397 = true := by
  decide +kernel
theorem d383 (C : Ctx P m) : St P x383 y383 9397 → False := by
  apply ofCertificate C c383 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d375 C
  · exact d379 C
  · exact d382 C

def x384 := hL92
def y384 := hL324
set_option maxHeartbeats 0 in
theorem c384 : windowCertificate [(x383, y383, 9397)] x384 y384 6113 = true := by
  decide +kernel
theorem d384 (C : Ctx P m) : St P x384 y384 6113 → False := by
  apply ofCertificate C c384 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d383 C

def x385 := [443] ++ hL71
def y385 := [1103,1031,823,761,617] ++ hL48
set_option maxHeartbeats 0 in
theorem c385 : windowCertificate [] x385 y385 885 = true := by
  decide +kernel
theorem d385 (C : Ctx P m) : St P x385 y385 885 → False := by
  apply ofCertificate C c385 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x386 := [524221] ++ hL239
def y386 := [2097023,1894271,1696951,1518071,1460167,1120901,786431,780287,699007,528383,524287] ++ hL463
set_option maxHeartbeats 0 in
theorem c386 : windowCertificate [] x386 y386 4193761 = true := by
  decide +kernel
theorem d386 (C : Ctx P m) : St P x386 y386 4193761 → False := by
  apply ofCertificate C c386 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x387 := [1696951,524287] ++ hL239
def y387 := [10449983,5978143,5224991,4483607,4194271,3145721,1518071,1460167,1120901,1048573,786431,780287,699007,528383,524221] ++ hL463
set_option maxHeartbeats 0 in
theorem c387 : windowCertificate [] x387 y387 6787801 = true := by
  decide +kernel
theorem d387 (C : Ctx P m) : St P x387 y387 6787801 → False := by
  apply ofCertificate C c387 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x388 := [12050431,11184127,10102783,4194271,524287] ++ hL239
def y388 := [10449983,8761007,8454143,8096383,5978143,5840671,5224991,5011927,4849367,4483607,3145721,2097023,1894271,1696951,1518071,1460167,1120901,1048573,786431,780287,699007,528383,524221] ++ hL463
set_option maxHeartbeats 0 in
theorem c388 : windowCertificate [] x388 y388 12050431 = true := by
  decide +kernel
theorem d388 (C : Ctx P m) : St P x388 y388 12050431 → False := by
  apply ofCertificate C c388 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x389 := [4194271,524287] ++ hL239
def y389 := [10449983,10181711,10102783,8761007,8454143,8096383,5978143,5840671,5224991,5011927,4849367,4483607,3145721,2097023,1894271,1696951,1518071,1460167,1120901,1048573,786431,780287,699007,528383,524221] ++ hL463
set_option maxHeartbeats 0 in
theorem c389 : windowCertificate [] x389 y389 8388541 = true := by
  decide +kernel
theorem d389 (C : Ctx P m) : St P x389 y389 8388541 → False := by
  apply ofCertificate C c389 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x390 := [4194271,524287] ++ hL239
def y390 := [5978143,5840671,5224991,5011927,4849367,4483607,3145721,2097023,1894271,1696951,1518071,1460167,1120901,1048573,786431,780287,699007,528383,524221] ++ hL463
set_option maxHeartbeats 0 in
theorem c390 : windowCertificate [(x388, y388, 12050431), (x389, y389, 8388541)] x390 y390 4194271 = true := by
  decide +kernel
theorem d390 (C : Ctx P m) : St P x390 y390 4194271 → False := by
  apply ofCertificate C c390 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d388 C
  · exact d389 C

def x391 := [4194271,524287] ++ hL239
def y391 := [5224991,5011927,4849367,4483607,3145721,2097023,1894271,1696951,1518071,1460167,1120901,1048573,786431,780287,699007,528383,524221] ++ hL463
set_option maxHeartbeats 0 in
theorem c391 : windowCertificate [(x390, y390, 4194271)] x391 y391 4194271 = true := by
  decide +kernel
theorem d391 (C : Ctx P m) : St P x391 y391 4194271 → False := by
  apply ofCertificate C c391 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d390 C

def x392 := [524287] ++ hL239
def y392 := [5224991,5011927,4849367,4483607,4194271,3145721,2097023,1894271,1696951,1518071,1460167,1120901,1048573,786431,780287,699007,528383,524221] ++ hL463
set_option maxHeartbeats 0 in
theorem c392 : windowCertificate [] x392 y392 4194289 = true := by
  decide +kernel
theorem d392 (C : Ctx P m) : St P x392 y392 4194289 → False := by
  apply ofCertificate C c392 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x393 := [524287] ++ hL239
def y393 := [1120901,1048573,786431,780287,699007,528383,524221] ++ hL463
set_option maxHeartbeats 0 in
theorem c393 : windowCertificate [(x387, y387, 6787801), (x391, y391, 4194271), (x392, y392, 4194289)] x393 y393 1048573 = true := by
  decide +kernel
theorem d393 (C : Ctx P m) : St P x393 y393 1048573 → False := by
  apply ofCertificate C c393 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d387 C
  · exact d391 C
  · exact d392 C

def x394 := hL239
def y394 := hL463
set_option maxHeartbeats 0 in
theorem c394 : windowCertificate [(x386, y386, 4193761), (x393, y393, 1048573)] x394 y394 524221 = true := by
  decide +kernel
theorem d394 (C : Ctx P m) : St P x394 y394 524221 → False := by
  apply ofCertificate C c394 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d386 C
  · exact d393 C

def x395 := [1048447,699007,524287] ++ hL226
def y395 := [786431,528383,451103,404113,326561,305471,262127,262111] ++ hL428
set_option maxHeartbeats 0 in
theorem c395 : windowCertificate [] x395 y395 1048447 = true := by
  decide +kernel
theorem d395 (C : Ctx P m) : St P x395 y395 1048447 → False := by
  apply ofCertificate C c395 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x396 := [1048447,524287] ++ hL226
def y396 := [786431,780287,699007,528383,451103,404113,326561,305471,262127,262111] ++ hL428
set_option maxHeartbeats 0 in
theorem c396 : windowCertificate [] x396 y396 1048447 = true := by
  decide +kernel
theorem d396 (C : Ctx P m) : St P x396 y396 1048447 → False := by
  apply ofCertificate C c396 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x397 := hL226
def y397 := [326561,305471,262127,262111] ++ hL428
set_option maxHeartbeats 0 in
theorem c397 : windowCertificate [(x395, y395, 1048447), (x396, y396, 1048447)] x397 y397 262141 = true := by
  decide +kernel
theorem d397 (C : Ctx P m) : St P x397 y397 262141 → False := by
  apply ofCertificate C c397 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d395 C
  · exact d396 C

def x398 := hL177
def y398 := hL257
set_option maxHeartbeats 0 in
theorem c398 : windowCertificate [(x394, y394, 524221), (x397, y397, 262141)] x398 y398 4933 = true := by
  decide +kernel
theorem d398 (C : Ctx P m) : St P x398 y398 4933 → False := by
  apply ofCertificate C c398 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d394 C
  · exact d397 C

def x399 := [8191,5503] ++ hL149
def y399 := [16381,14207,9397,7103,6143,4933] ++ hL232
set_option maxHeartbeats 0 in
theorem c399 : windowCertificate [] x399 y399 32761 = true := by
  decide +kernel
theorem d399 (C : Ctx P m) : St P x399 y399 32761 → False := by
  apply ofCertificate C c399 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x400 := [10108927,4194271,1048573,524287,131071,16381,12721,8191,6361,3181] ++ hL124
def y400 := [17934431,12482321,12050431,6291437,5978143,4483607,3761231,1120901,947711,786431,780287,470153,393143,195071,157951,118463,70607,48767,9871,6143,3701,2467] ++ hL199
set_option maxHeartbeats 0 in
theorem c400 : windowCertificate [] x400 y400 20217853 = true := by
  decide +kernel
theorem d400 (C : Ctx P m) : St P x400 y400 20217853 → False := by
  apply ofCertificate C c400 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x401 := [1048573,524287,131071,16381,12721,8191,6361,3181] ++ hL124
def y401 := [3761231,1120901,947711,786431,780287,470153,393143,195071,157951,118463,70607,48767,9871,6143,3701,2467] ++ hL199
set_option maxHeartbeats 0 in
theorem c401 : windowCertificate [(x400, y400, 20217853)] x401 y401 2097145 = true := by
  decide +kernel
theorem d401 (C : Ctx P m) : St P x401 y401 2097145 → False := by
  apply ofCertificate C c401 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d400 C

def x402 := hL124
def y402 := [2467] ++ hL199
set_option maxHeartbeats 0 in
theorem c402 : windowCertificate [(x401, y401, 2097145)] x402 y402 2941 = true := by
  decide +kernel
theorem d402 (C : Ctx P m) : St P x402 y402 2941 → False := by
  apply ofCertificate C c402 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d401 C

def x403 := hL96
def y403 := [2207,2063,1523,1471] ++ hL146
set_option maxHeartbeats 0 in
theorem c403 : windowCertificate [] x403 y403 2465 = true := by
  decide +kernel
theorem d403 (C : Ctx P m) : St P x403 y403 2465 → False := by
  apply ofCertificate C c403 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x404 := [50893,25447,8191,3181,823,761] ++ hL71
def y404 := [39503,36527,35327,19751,16381,8831,6361,6143,4937,2207,2063,1471,1103,1031,887] ++ hL80
set_option maxHeartbeats 0 in
theorem c404 : windowCertificate [] x404 y404 50893 = true := by
  decide +kernel
theorem d404 (C : Ctx P m) : St P x404 y404 50893 → False := by
  apply ofCertificate C c404 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x405 := [823,761] ++ hL71
def y405 := [2207,2063,1471,1103,1031,887] ++ hL80
set_option maxHeartbeats 0 in
theorem c405 : windowCertificate [(x404, y404, 50893)] x405 y405 1645 = true := by
  decide +kernel
theorem d405 (C : Ctx P m) : St P x405 y405 1645 → False := by
  apply ofCertificate C c405 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d404 C

def x406 := [56767,1471,887] ++ hL102
def y406 := [262127,195071,131071,131063,70607,66047,48767,39503,33023,19751,8191,6143,5503,4937,4127,3547,2063,1523,1103,1031] ++ hL142
set_option maxHeartbeats 0 in
theorem c406 : windowCertificate [] x406 y406 227065 = true := by
  decide +kernel
theorem d406 (C : Ctx P m) : St P x406 y406 227065 → False := by
  apply ofCertificate C c406 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x407 := [75181,65983,37591,8191,1471,1031] ++ hL102
def y407 := [395897,316031,262111,196583,131071,70607,39503,19751,16381,14207,9397,7103,6143,4937,1523,1103] ++ hL169
set_option maxHeartbeats 0 in
theorem c407 : windowCertificate [] x407 y407 300721 = true := by
  decide +kernel
theorem d407 (C : Ctx P m) : St P x407 y407 300721 → False := by
  apply ofCertificate C c407 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x408 := [262111,131071,65983,37591,8191,1471,1031] ++ hL102
def y408 := [395897,316031,196583,75181,70607,39503,19751,16381,14207,9397,7103,6143,4937,1523,1103] ++ hL169
set_option maxHeartbeats 0 in
theorem c408 : windowCertificate [] x408 y408 524221 = true := by
  decide +kernel
theorem d408 (C : Ctx P m) : St P x408 y408 524221 → False := by
  apply ofCertificate C c408 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x409 := [524287,524221,262111,131071,75181,37591,8191,1471,1031] ++ hL102
def y409 := [786431,316031,196583,70607,65983,39503,19751,16381,14207,9397,7103,6143,4937,1523,1103] ++ hL169
set_option maxHeartbeats 0 in
theorem c409 : windowCertificate [] x409 y409 1048573 = true := by
  decide +kernel
theorem d409 (C : Ctx P m) : St P x409 y409 1048573 → False := by
  apply ofCertificate C c409 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x410 := [37591,8191,1471,1031] ++ hL102
def y410 := [39503,19751,16381,14207,9397,7103,6143,4937,1523,1103] ++ hL169
set_option maxHeartbeats 0 in
theorem c410 : windowCertificate [(x407, y407, 300721), (x408, y408, 524221), (x409, y409, 1048573)] x410 y410 37591 = true := by
  decide +kernel
theorem d410 (C : Ctx P m) : St P x410 y410 37591 → False := by
  apply ofCertificate C c410 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d407 C
  · exact d408 C
  · exact d409 C

def x411 := [1471,1031] ++ hL102
def y411 := [7103,6143,4937,1523,1103] ++ hL169
set_option maxHeartbeats 0 in
theorem c411 : windowCertificate [(x410, y410, 37591)] x411 y411 5881 = true := by
  decide +kernel
theorem d411 (C : Ctx P m) : St P x411 y411 5881 → False := by
  apply ofCertificate C c411 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d410 C

def x412 := [524287,524221,262111,131071,25447,8191,3181,1523,1471] ++ hL102
def y412 := [786431,316031,305363,196583,152681,70607,50893,39503,36551,19751,16381,9137,6361,6143,6091,4937,2063,1151,1103,1031] ++ hL169
set_option maxHeartbeats 0 in
theorem c412 : windowCertificate [] x412 y412 1048573 = true := by
  decide +kernel
theorem d412 (C : Ctx P m) : St P x412 y412 1048573 → False := by
  apply ofCertificate C c412 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x413 := [3181,1523,1471] ++ hL102
def y413 := [4937,2063,1151,1103,1031] ++ hL169
set_option maxHeartbeats 0 in
theorem c413 : windowCertificate [(x412, y412, 1048573)] x413 y413 3181 = true := by
  decide +kernel
theorem d413 (C : Ctx P m) : St P x413 y413 3181 → False := by
  apply ofCertificate C c413 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d412 C

def x414 := [194911,131071,8191,6091,5503,1523,1471] ++ hL102
def y414 := [196583,132071,73091,70607,60901,39503,19751,16381,14207,7103,6143,4937,4127,3181,2063,1151,1103,1031] ++ hL169
set_option maxHeartbeats 0 in
theorem c414 : windowCertificate [] x414 y414 194911 = true := by
  decide +kernel
theorem d414 (C : Ctx P m) : St P x414 y414 194911 → False := by
  apply ofCertificate C c414 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x415 := [8191,6091,5503,1523,1471] ++ hL102
def y415 := [39503,19751,16381,14207,7103,6143,4937,4127,3181,2063,1151,1103,1031] ++ hL169
set_option maxHeartbeats 0 in
theorem c415 : windowCertificate [(x414, y414, 194911)] x415 y415 32761 = true := by
  decide +kernel
theorem d415 (C : Ctx P m) : St P x415 y415 32761 → False := by
  apply ofCertificate C c415 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d414 C

def x416 := [1471] ++ hL102
def y416 := [2663,2063,1523,1151,1103,1031] ++ hL169
set_option maxHeartbeats 0 in
theorem c416 : windowCertificate [] x416 y416 2941 = true := by
  decide +kernel
theorem d416 (C : Ctx P m) : St P x416 y416 2941 → False := by
  apply ofCertificate C c416 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x417 := hL102
def y417 := [1471,1151,1103,1031] ++ hL169
set_option maxHeartbeats 0 in
theorem c417 : windowCertificate [] x417 y417 823 = true := by
  decide +kernel
theorem d417 (C : Ctx P m) : St P x417 y417 823 → False := by
  apply ofCertificate C c417 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x418 := hL102
def y418 := hL142
set_option maxHeartbeats 0 in
theorem c418 : windowCertificate [(x406, y406, 227065), (x411, y411, 5881), (x413, y413, 3181), (x415, y415, 32761), (x416, y416, 2941), (x417, y417, 823)] x418 y418 823 = true := by
  decide +kernel
theorem d418 (C : Ctx P m) : St P x418 y418 823 → False := by
  apply ofCertificate C c418 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d406 C
  · exact d411 C
  · exact d413 C
  · exact d415 C
  · exact d416 C
  · exact d417 C

def x419 := hL71
def y419 := [1151,1103,1031,887,827,823] ++ hL117
set_option maxHeartbeats 0 in
theorem c419 : windowCertificate [] x419 y419 1009 = true := by
  decide +kernel
theorem d419 (C : Ctx P m) : St P x419 y419 1009 → False := by
  apply ofCertificate C c419 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x420 := hL71
def y420 := hL80
set_option maxHeartbeats 0 in
theorem c420 : windowCertificate [(x405, y405, 1645), (x418, y418, 823), (x419, y419, 1009)] x420 y420 505 = true := by
  decide +kernel
theorem d420 (C : Ctx P m) : St P x420 y420 505 → False := by
  apply ofCertificate C c420 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d405 C
  · exact d418 C
  · exact d419 C

def x421 := hL71
def y421 := hL21
set_option maxHeartbeats 0 in
theorem c421 : windowCertificate [(x93, y93, 101761), (x94, y94, 8253), (x95, y95, 4943), (x97, y97, 121921), (x186, y186, 5503), (x220, y220, 6143), (x222, y222, 52321), (x230, y230, 56821), (x231, y231, 11743), (x244, y244, 7621), (x331, y331, 5857), (x333, y333, 12721), (x373, y373, 5503), (x374, y374, 8191), (x384, y384, 6113), (x385, y385, 885), (x398, y398, 4933), (x399, y399, 32761), (x402, y402, 2941), (x403, y403, 2465), (x420, y420, 505)] x421 y421 253 = true := by
  decide +kernel
theorem d421 (C : Ctx P m) : St P x421 y421 253 → False := by
  apply ofCertificate C c421 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d93 C
  · exact d94 C
  · exact d95 C
  · exact d97 C
  · exact d186 C
  · exact d220 C
  · exact d222 C
  · exact d230 C
  · exact d231 C
  · exact d244 C
  · exact d331 C
  · exact d333 C
  · exact d373 C
  · exact d374 C
  · exact d384 C
  · exact d385 C
  · exact d398 C
  · exact d399 C
  · exact d402 C
  · exact d403 C
  · exact d420 C

def x422 := [367,191] ++ hL55
def y422 := [617,443,383,257,137,127,73,71,47,17,3]
set_option maxHeartbeats 0 in
theorem c422 : windowCertificate [] x422 y422 733 = true := by
  decide +kernel
theorem d422 (C : Ctx P m) : St P x422 y422 733 → False := by
  apply ofCertificate C c422 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x423 := hL55
def y423 := [191,137,127,73,71,47,17,3]
set_option maxHeartbeats 0 in
theorem c423 : windowCertificate [] x423 y423 205 = true := by
  decide +kernel
theorem d423 (C : Ctx P m) : St P x423 y423 205 → False := by
  apply ofCertificate C c423 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x424 := hL55
def y424 := [127,73,71,47,17,3]
set_option maxHeartbeats 0 in
theorem c424 : windowCertificate [(x422, y422, 733), (x423, y423, 205)] x424 y424 103 = true := by
  decide +kernel
theorem d424 (C : Ctx P m) : St P x424 y424 103 → False := by
  apply ofCertificate C c424 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d422 C
  · exact d423 C

def x425 := [127] ++ hL38
def y425 := [191,137,103,73,71,47,17,3]
set_option maxHeartbeats 0 in
theorem c425 : windowCertificate [] x425 y425 127 = true := by
  decide +kernel
theorem d425 (C : Ctx P m) : St P x425 y425 127 → False := by
  apply ofCertificate C c425 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x426 := hL38
def y426 := [71,47,17,3]
set_option maxHeartbeats 0 in
theorem c426 : windowCertificate [(x38, y38, 761), (x39, y39, 8221), (x40, y40, 7591), (x43, y43, 5857), (x91, y91, 289), (x421, y421, 253), (x424, y424, 103), (x425, y425, 127)] x426 y426 43 = true := by
  decide +kernel
theorem d426 (C : Ctx P m) : St P x426 y426 43 → False := by
  apply ofCertificate C c426 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d38 C
  · exact d39 C
  · exact d40 C
  · exact d43 C
  · exact d91 C
  · exact d421 C
  · exact d424 C
  · exact d425 C

def x427 := [1033] ++ hL70
def y427 := [9343,8831,8263,8191,7591,6197,6143,5693,4783,3301,2207,1663,1523,1471,1103] ++ hL194
set_option maxHeartbeats 0 in
theorem c427 : windowCertificate [] x427 y427 16513 = true := by
  decide +kernel
theorem d427 (C : Ctx P m) : St P x427 y427 16513 → False := by
  apply ofCertificate C c427 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x428 := [131071,26407,3301] ++ hL108
def y428 := [144383,70607,52813,38543,33791,28031,18047,13723,9343,8447,8191,6203,6143,4817] ++ hL271
set_option maxHeartbeats 0 in
theorem c428 : windowCertificate [] x428 y428 131071 = true := by
  decide +kernel
theorem d428 (C : Ctx P m) : St P x428 y428 131071 → False := by
  apply ofCertificate C c428 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x429 := [16381,8191,7591] ++ hL108
def y429 := [48767,33791,18047,16763,8447] ++ hL336
set_option maxHeartbeats 0 in
theorem c429 : windowCertificate [] x429 y429 32761 = true := by
  decide +kernel
theorem d429 (C : Ctx P m) : St P x429 y429 32761 → False := by
  apply ofCertificate C c429 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x430 := [1048573,770047,524287,524221,262111,131071,9343] ++ hL161
def y430 := [49938431,33292033,28111871,26922241,17934431,13946123,12050431,6291437,5978143,4620281,4483607,4194271,3587711,2324353,1756991,1120901,896927,786431,780287,288767,196583,195071,144383,70607,48767,18301,18047,16381] ++ hL365
set_option maxHeartbeats 0 in
theorem c430 : windowCertificate [] x430 y430 33554305 = true := by
  decide +kernel
theorem d430 (C : Ctx P m) : St P x430 y430 33554305 → False := by
  apply ofCertificate C c430 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x431 := [524287,524221,262111,131071,9343] ++ hL161
def y431 := [288767,196583,195071,144383,70607,48767,18301,18047,16381] ++ hL365
set_option maxHeartbeats 0 in
theorem c431 : windowCertificate [(x430, y430, 33554305)] x431 y431 524287 = true := by
  decide +kernel
theorem d431 (C : Ctx P m) : St P x431 y431 524287 → False := by
  apply ofCertificate C c431 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d430 C

def x432 := [131071,9343] ++ hL161
def y432 := [196583,195071,144383,70607,48767,18301,18047,16381] ++ hL365
set_option maxHeartbeats 0 in
theorem c432 : windowCertificate [(x431, y431, 524287)] x432 y432 131071 = true := by
  decide +kernel
theorem d432 (C : Ctx P m) : St P x432 y432 131071 → False := by
  apply ofCertificate C c432 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d431 C

def x433 := [18301,16381] ++ hL161
def y433 := [144383,131071,74167,70607,48767,28031,18541,18047] ++ hL393
set_option maxHeartbeats 0 in
theorem c433 : windowCertificate [] x433 y433 146401 = true := by
  decide +kernel
theorem d433 (C : Ctx P m) : St P x433 y433 146401 → False := by
  apply ofCertificate C c433 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x434 := [33548287,524287,131071,18541,16381] ++ hL161
def y434 := [82578623,67108351,28111871,26922241,16777183,12050431,10457123,9492991,7119743,6881551,4619441,4424767,4194271,3145721,3079627,2373247,1756991,1155071,1048573,829643,786431,770047,393143,288767,144383,70607,18301,18047] ++ hL393
set_option maxHeartbeats 0 in
theorem c434 : windowCertificate [] x434 y434 67096573 = true := by
  decide +kernel
theorem d434 (C : Ctx P m) : St P x434 y434 67096573 → False := by
  apply ofCertificate C c434 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x435 := [524287,131071,18541,16381] ++ hL161
def y435 := [16777183,12050431,10457123,9492991,7119743,6881551,4619441,4424767,4194271,3145721,3079627,2373247,1756991,1155071,1048573,829643,786431,770047,393143,288767,144383,70607,18301,18047] ++ hL393
set_option maxHeartbeats 0 in
theorem c435 : windowCertificate [(x434, y434, 67096573)] x435 y435 16777153 = true := by
  decide +kernel
theorem d435 (C : Ctx P m) : St P x435 y435 16777153 → False := by
  apply ofCertificate C c435 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d434 C

def x436 := [16381] ++ hL161
def y436 := [18301,18047] ++ hL393
set_option maxHeartbeats 0 in
theorem c436 : windowCertificate [(x435, y435, 16777153)] x436 y436 16381 = true := by
  decide +kernel
theorem d436 (C : Ctx P m) : St P x436 y436 16381 → False := by
  apply ofCertificate C c436 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d435 C

def x437 := [146407,131071,18541,18301] ++ hL161
def y437 := [524287,288767,262111,196583,144383,70607,18047,16381] ++ hL393
set_option maxHeartbeats 0 in
theorem c437 : windowCertificate [] x437 y437 585625 = true := by
  decide +kernel
theorem d437 (C : Ctx P m) : St P x437 y437 585625 → False := by
  apply ofCertificate C c437 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x438 := [2373247,524287,524221,262111,131071,18541,18301] ++ hL161
def y438 := [3145721,1155071,1048573,829643,786431,770047,288767,196583,146407,144383,70607,18047,16381] ++ hL393
set_option maxHeartbeats 0 in
theorem c438 : windowCertificate [] x438 y438 2373247 = true := by
  decide +kernel
theorem d438 (C : Ctx P m) : St P x438 y438 2373247 → False := by
  apply ofCertificate C c438 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x439 := [4194271,1048573,770047,524287,262111,131071,18541,18301] ++ hL161
def y439 := [7119743,6291437,4620281,2373247,786431,524221,288767,196583,146407,144383,70607,18047,16381] ++ hL393
set_option maxHeartbeats 0 in
theorem c439 : windowCertificate [] x439 y439 8388541 = true := by
  decide +kernel
theorem d439 (C : Ctx P m) : St P x439 y439 8388541 → False := by
  apply ofCertificate C c439 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x440 := [262111,131071,18541,18301] ++ hL161
def y440 := [288767,196583,146407,144383,70607,18047,16381] ++ hL393
set_option maxHeartbeats 0 in
theorem c440 : windowCertificate [(x438, y438, 2373247), (x439, y439, 8388541)] x440 y440 524221 = true := by
  decide +kernel
theorem d440 (C : Ctx P m) : St P x440 y440 524221 → False := by
  apply ofCertificate C c440 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d438 C
  · exact d439 C

def x441 := [18541,18301] ++ hL161
def y441 := [144383,131071,70607,18047,16381] ++ hL393
set_option maxHeartbeats 0 in
theorem c441 : windowCertificate [] x441 y441 74161 = true := by
  decide +kernel
theorem d441 (C : Ctx P m) : St P x441 y441 74161 → False := by
  apply ofCertificate C c441 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x442 := hL161
def y442 := hL393
set_option maxHeartbeats 0 in
theorem c442 : windowCertificate [(x433, y433, 146401), (x436, y436, 16381), (x437, y437, 585625), (x440, y440, 524221), (x441, y441, 74161)] x442 y442 9151 = true := by
  decide +kernel
theorem d442 (C : Ctx P m) : St P x442 y442 9151 → False := by
  apply ofCertificate C c442 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d433 C
  · exact d436 C
  · exact d437 C
  · exact d440 C
  · exact d441 C

def x443 := [9343] ++ hL137
def y443 := [9151] ++ hL365
set_option maxHeartbeats 0 in
theorem c443 : windowCertificate [] x443 y443 9343 = true := by
  decide +kernel
theorem d443 (C : Ctx P m) : St P x443 y443 9343 → False := by
  apply ofCertificate C c443 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x444 := hL137
def y444 := hL365
set_option maxHeartbeats 0 in
theorem c444 : windowCertificate [(x432, y432, 131071), (x442, y442, 9151), (x443, y443, 9343)] x444 y444 8191 = true := by
  decide +kernel
theorem d444 (C : Ctx P m) : St P x444 y444 8191 → False := by
  apply ofCertificate C c444 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d432 C
  · exact d442 C
  · exact d443 C

def x445 := [8191,1663] ++ hL70
def y445 := [8447,6203,6143,4817,2207,2161,2111] ++ hL251
set_option maxHeartbeats 0 in
theorem c445 : windowCertificate [] x445 y445 8191 = true := by
  decide +kernel
theorem d445 (C : Ctx P m) : St P x445 y445 8191 → False := by
  apply ofCertificate C c445 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x446 := [262111,131071,8191,2287,2161] ++ hL70
def y446 := [196583,195071,149503,74167,69151,48767,28031,25931,18541,16381,13721,9343,6143,2111,1663] ++ hL251
set_option maxHeartbeats 0 in
theorem c446 : windowCertificate [] x446 y446 524221 = true := by
  decide +kernel
theorem d446 (C : Ctx P m) : St P x446 y446 524221 → False := by
  apply ofCertificate C c446 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x447 := [8191,2287,2161] ++ hL70
def y447 := [74167,69151,48767,28031,25931,18541,16381,13721,9343,6143,2111,1663] ++ hL251
set_option maxHeartbeats 0 in
theorem c447 : windowCertificate [(x446, y446, 524221)] x447 y447 131041 = true := by
  decide +kernel
theorem d447 (C : Ctx P m) : St P x447 y447 131041 → False := by
  apply ofCertificate C c447 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d446 C

def x448 := [524287,26407,9343,8191,3301,2161] ++ hL70
def y448 := [786431,633767,285251,262111,196583,131071,95083,69151,52813,33791,25931,16381,8447,6143,4817,2287,2111,1663] ++ hL251
set_option maxHeartbeats 0 in
theorem c448 : windowCertificate [] x448 y448 524287 = true := by
  decide +kernel
theorem d448 (C : Ctx P m) : St P x448 y448 524287 → False := by
  apply ofCertificate C c448 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x449 := [26407,16381,8191,3301,2161] ++ hL70
def y449 := [38543,33791,28031,25931,9343,8447,6143,4817,2287,2111,1663] ++ hL251
set_option maxHeartbeats 0 in
theorem c449 : windowCertificate [] x449 y449 52813 = true := by
  decide +kernel
theorem d449 (C : Ctx P m) : St P x449 y449 52813 → False := by
  apply ofCertificate C c449 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x450 := [8191,3301,2161] ++ hL70
def y450 := [8447,6143,4817,2287,2111,1663] ++ hL251
set_option maxHeartbeats 0 in
theorem c450 : windowCertificate [(x448, y448, 524287), (x449, y449, 52813)] x450 y450 8191 = true := by
  decide +kernel
theorem d450 (C : Ctx P m) : St P x450 y450 8191 → False := by
  apply ofCertificate C c450 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d448 C
  · exact d449 C

def x451 := [2161] ++ hL70
def y451 := [2111,1663] ++ hL251
set_option maxHeartbeats 0 in
theorem c451 : windowCertificate [(x447, y447, 131041), (x450, y450, 8191)] x451 y451 2161 = true := by
  decide +kernel
theorem d451 (C : Ctx P m) : St P x451 y451 2161 → False := by
  apply ofCertificate C c451 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d447 C
  · exact d450 C

def x452 := hL70
def y452 := [3301,2287,2207,2161,2111,1663] ++ hL251
set_option maxHeartbeats 0 in
theorem c452 : windowCertificate [] x452 y452 4033 = true := by
  decide +kernel
theorem d452 (C : Ctx P m) : St P x452 y452 4033 → False := by
  apply ofCertificate C c452 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x453 := hL70
def y453 := hL251
set_option maxHeartbeats 0 in
theorem c453 : windowCertificate [(x445, y445, 8191), (x451, y451, 2161), (x452, y452, 4033)] x453 y453 1009 = true := by
  decide +kernel
theorem d453 (C : Ctx P m) : St P x453 y453 1009 → False := by
  apply ofCertificate C c453 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d445 C
  · exact d451 C
  · exact d452 C

def x454 := hL70
def y454 := hL15
set_option maxHeartbeats 0 in
theorem c454 : windowCertificate [(x427, y427, 16513), (x428, y428, 131071), (x429, y429, 32761), (x444, y444, 8191), (x453, y453, 1009)] x454 y454 127 = true := by
  decide +kernel
theorem d454 (C : Ctx P m) : St P x454 y454 127 → False := by
  apply ofCertificate C c454 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d427 C
  · exact d428 C
  · exact d429 C
  · exact d444 C
  · exact d453 C

def x455 := [8191,1627,733] ++ hL91
def y455 := [9887,6143,4943,4397,3253,1523,1033,887,823,761,751] ++ hL97
set_option maxHeartbeats 0 in
theorem c455 : windowCertificate [] x455 y455 8191 = true := by
  decide +kernel
theorem d455 (C : Ctx P m) : St P x455 y455 8191 → False := by
  apply ofCertificate C c455 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x456 := [262111,210943,131071,8191,6007,1627] ++ hL115
def y456 := [312383,196583,195071,156971,144167,79103,48767,39551,39047,26161,16381,13183,11743,9887,8807,6143,4943,3253] ++ hL214
set_option maxHeartbeats 0 in
theorem c456 : windowCertificate [] x456 y456 262111 = true := by
  decide +kernel
theorem d456 (C : Ctx P m) : St P x456 y456 262111 → False := by
  apply ofCertificate C c456 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x457 := [262111,131071,8191,6007,1627] ++ hL115
def y457 := [335161,312383,210943,196583,195071,156971,144167,79103,48767,39551,39047,26161,16381,13183,11743,9887,8807,6143,4943,3253] ++ hL214
set_option maxHeartbeats 0 in
theorem c457 : windowCertificate [] x457 y457 262111 = true := by
  decide +kernel
theorem d457 (C : Ctx P m) : St P x457 y457 262111 → False := by
  apply ofCertificate C c457 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x458 := [131071,8191,6007,1627] ++ hL115
def y458 := [210943,196583,195071,156971,144167,79103,48767,39551,39047,26161,16381,13183,11743,9887,8807,6143,4943,3253] ++ hL214
set_option maxHeartbeats 0 in
theorem c458 : windowCertificate [(x457, y457, 262111)] x458 y458 131071 = true := by
  decide +kernel
theorem d458 (C : Ctx P m) : St P x458 y458 131071 → False := by
  apply ofCertificate C c458 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d457 C

def x459 := [8191,6007,1627] ++ hL115
def y459 := [210943,196583,195071,156971,144167,131071,79103,48767,39551,39047,26161,16381,13183,11743,9887,8807,6143,4943,3253] ++ hL214
set_option maxHeartbeats 0 in
theorem c459 : windowCertificate [] x459 y459 262081 = true := by
  decide +kernel
theorem d459 (C : Ctx P m) : St P x459 y459 262081 → False := by
  apply ofCertificate C c459 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x460 := [8191,6007,1627] ++ hL115
def y460 := [79103,48767,39551,39047,26161,16381,13183,11743,9887,8807,6143,4943,3253] ++ hL214
set_option maxHeartbeats 0 in
theorem c460 : windowCertificate [(x456, y456, 262111), (x458, y458, 131071), (x459, y459, 262081)] x460 y460 131041 = true := by
  decide +kernel
theorem d460 (C : Ctx P m) : St P x460 y460 131041 → False := by
  apply ofCertificate C c460 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d456 C
  · exact d458 C
  · exact d459 C

def x461 := [11743,8191,1627] ++ hL115
def y461 := [9887,9011,8807,6143,6007,4943,3253] ++ hL214
set_option maxHeartbeats 0 in
theorem c461 : windowCertificate [] x461 y461 11743 = true := by
  decide +kernel
theorem d461 (C : Ctx P m) : St P x461 y461 11743 → False := by
  apply ofCertificate C c461 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x462 := [1627] ++ hL115
def y462 := hL214
set_option maxHeartbeats 0 in
theorem c462 : windowCertificate [(x460, y460, 131041), (x461, y461, 11743)] x462 y462 3253 = true := by
  decide +kernel
theorem d462 (C : Ctx P m) : St P x462 y462 3253 → False := by
  apply ofCertificate C c462 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d460 C
  · exact d461 C

def x463 := hL115
def y463 := [4943,2441,2111,1627] ++ hL214
set_option maxHeartbeats 0 in
theorem c463 : windowCertificate [] x463 y463 6001 = true := by
  decide +kernel
theorem d463 (C : Ctx P m) : St P x463 y463 6001 → False := by
  apply ofCertificate C c463 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x464 := hL91
def y464 := [761,751] ++ hL113
set_option maxHeartbeats 0 in
theorem c464 : windowCertificate [] x464 y464 733 = true := by
  decide +kernel
theorem d464 (C : Ctx P m) : St P x464 y464 733 → False := by
  apply ofCertificate C c464 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x465 := hL72
def y465 := hL32
set_option maxHeartbeats 0 in
theorem c465 : windowCertificate [(x455, y455, 8191), (x462, y462, 3253), (x463, y463, 6001), (x464, y464, 733)] x465 y465 253 = true := by
  decide +kernel
theorem d465 (C : Ctx P m) : St P x465 y465 253 → False := by
  apply ofCertificate C c465 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d455 C
  · exact d462 C
  · exact d463 C
  · exact d464 C

def x466 := hL39
def y466 := [43,17,3]
set_option maxHeartbeats 0 in
theorem c466 : windowCertificate [(x454, y454, 127), (x465, y465, 253)] x466 y466 47 = true := by
  decide +kernel
theorem d466 (C : Ctx P m) : St P x466 y466 47 → False := by
  apply ofCertificate C c466 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d454 C
  · exact d465 C

def x467 := [33548287,4194271,131071,16381] ++ hL182
def y467 := [29321471,23594621,20575487,20414741,17137663,14515583,12482321,10123457,10046207,5774591,5143871,2125471,1723807,1443647,1209631,962431,907223,797051,786431,780287,524287,393143,372871,240607,210943,195071,156971,149503,90227,79103,74167,66943,50207,48767,39551,28031,26161,18541] ++ hL261
set_option maxHeartbeats 0 in
theorem c467 : windowCertificate [] x467 y467 33548287 = true := by
  decide +kernel
theorem d467 (C : Ctx P m) : St P x467 y467 33548287 → False := by
  apply ofCertificate C c467 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x468 := [4194271,131071,16381] ++ hL182
def y468 := [33548287,29321471,23594621,20575487,20414741,17137663,14515583,12482321,10123457,10046207,5774591,5143871,2125471,1723807,1443647,1209631,962431,907223,797051,786431,780287,524287,393143,372871,240607,210943,195071,156971,149503,90227,79103,74167,66943,50207,48767,39551,28031,26161,18541] ++ hL261
set_option maxHeartbeats 0 in
theorem c468 : windowCertificate [] x468 y468 33554161 = true := by
  decide +kernel
theorem d468 (C : Ctx P m) : St P x468 y468 33554161 → False := by
  apply ofCertificate C c468 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x469 := [131071,16381] ++ hL182
def y469 := [2125471,1723807,1443647,1209631,962431,907223,797051,786431,780287,524287,393143,372871,240607,210943,195071,156971,149503,90227,79103,74167,66943,50207,48767,39551,28031,26161,18541] ++ hL261
set_option maxHeartbeats 0 in
theorem c469 : windowCertificate [(x467, y467, 33548287), (x468, y468, 33554161)] x469 y469 4194241 = true := by
  decide +kernel
theorem d469 (C : Ctx P m) : St P x469 y469 4194241 → False := by
  apply ofCertificate C c469 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d467 C
  · exact d468 C

def x470 := [16381] ++ hL182
def y470 := [195071,156971,149503,131071,90227,79103,74167,66943,50207,48767,39551,28031,26161,18541] ++ hL261
set_option maxHeartbeats 0 in
theorem c470 : windowCertificate [] x470 y470 131041 = true := by
  decide +kernel
theorem d470 (C : Ctx P m) : St P x470 y470 131041 → False := by
  apply ofCertificate C c470 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x471 := [210943,131071,18541] ++ hL182
def y471 := [262111,196583,79103,66943,50207,39551] ++ hL270
set_option maxHeartbeats 0 in
theorem c471 : windowCertificate [] x471 y471 421885 = true := by
  decide +kernel
theorem d471 (C : Ctx P m) : St P x471 y471 421885 → False := by
  apply ofCertificate C c471 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x472 := [524287,262111,131071,18541] ++ hL182
def y472 := [1048573,907223,786431,524221,210943,196583,79103,66943,50207,39551] ++ hL270
set_option maxHeartbeats 0 in
theorem c472 : windowCertificate [] x472 y472 1048573 = true := by
  decide +kernel
theorem d472 (C : Ctx P m) : St P x472 y472 1048573 → False := by
  apply ofCertificate C c472 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x473 := [262111,131071,18541] ++ hL182
def y473 := [210943,196583,79103,66943,50207,39551] ++ hL270
set_option maxHeartbeats 0 in
theorem c473 : windowCertificate [(x472, y472, 1048573)] x473 y473 524221 = true := by
  decide +kernel
theorem d473 (C : Ctx P m) : St P x473 y473 524221 → False := by
  apply ofCertificate C c473 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d472 C

def x474 := [18541] ++ hL182
def y474 := [79103,66943,50207,39551] ++ hL270
set_option maxHeartbeats 0 in
theorem c474 : windowCertificate [(x471, y471, 421885), (x473, y473, 524221)] x474 y474 74161 = true := by
  decide +kernel
theorem d474 (C : Ctx P m) : St P x474 y474 74161 → False := by
  apply ofCertificate C c474 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d471 C
  · exact d473 C

def x475 := [1048447,524287,131071,52321,26161] ++ hL182
def y475 := [1048573,786431,262111,196583,149503,66943,50207,28031,18541] ++ hL270
set_option maxHeartbeats 0 in
theorem c475 : windowCertificate [] x475 y475 1048447 = true := by
  decide +kernel
theorem d475 (C : Ctx P m) : St P x475 y475 1048447 → False := by
  apply ofCertificate C c475 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x476 := [131071,52321,26161] ++ hL182
def y476 := [262111,196583,149503,66943,50207,28031,18541] ++ hL270
set_option maxHeartbeats 0 in
theorem c476 : windowCertificate [(x475, y475, 1048447)] x476 y476 524281 = true := by
  decide +kernel
theorem d476 (C : Ctx P m) : St P x476 y476 524281 → False := by
  apply ofCertificate C c476 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d475 C

def x477 := [52321,26161] ++ hL182
def y477 := [66943,50207,28031,18541] ++ hL270
set_option maxHeartbeats 0 in
theorem c477 : windowCertificate [(x476, y476, 524281)] x477 y477 104641 = true := by
  decide +kernel
theorem d477 (C : Ctx P m) : St P x477 y477 104641 → False := by
  apply ofCertificate C c477 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d476 C

def x478 := [26161] ++ hL182
def y478 := [52321,50207,28031,18541] ++ hL270
set_option maxHeartbeats 0 in
theorem c478 : windowCertificate [] x478 y478 52321 = true := by
  decide +kernel
theorem d478 (C : Ctx P m) : St P x478 y478 52321 → False := by
  apply ofCertificate C c478 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x479 := hL182
def y479 := hL270
set_option maxHeartbeats 0 in
theorem c479 : windowCertificate [(x474, y474, 74161), (x477, y477, 104641), (x478, y478, 52321)] x479 y479 16381 = true := by
  decide +kernel
theorem d479 (C : Ctx P m) : St P x479 y479 16381 → False := by
  apply ofCertificate C c479 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d474 C
  · exact d477 C
  · exact d478 C

def x480 := hL138
def y480 := [9887,9343,8807,8191] ++ hL181
set_option maxHeartbeats 0 in
theorem c480 : windowCertificate [] x480 y480 8353 = true := by
  decide +kernel
theorem d480 (C : Ctx P m) : St P x480 y480 8353 → False := by
  apply ofCertificate C c480 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x481 := hL138
def y481 := hL181
set_option maxHeartbeats 0 in
theorem c481 : windowCertificate [(x469, y469, 4194241), (x470, y470, 131041), (x479, y479, 16381), (x480, y480, 8353)] x481 y481 4177 = true := by
  decide +kernel
theorem d481 (C : Ctx P m) : St P x481 y481 4177 → False := by
  apply ofCertificate C c481 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d469 C
  · exact d470 C
  · exact d479 C
  · exact d480 C

def x482 := hL74
def y482 := [131,71,47,43,17,3]
set_option maxHeartbeats 0 in
theorem c482 : windowCertificate [] x482 y482 127 = true := by
  decide +kernel
theorem d482 (C : Ctx P m) : St P x482 y482 127 → False := by
  apply ofCertificate C c482 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x483 := hL43
def y483 := [71,47,43,17,3]
set_option maxHeartbeats 0 in
theorem c483 : windowCertificate [(x481, y481, 4177), (x482, y482, 127)] x483 y483 73 = true := by
  decide +kernel
theorem d483 (C : Ctx P m) : St P x483 y483 73 → False := by
  apply ofCertificate C c483 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d481 C
  · exact d482 C

def x484 := hL27
def y484 := [73,71,47,43,17,3]
set_option maxHeartbeats 0 in
theorem c484 : windowCertificate [] x484 y484 73 = true := by
  decide +kernel
theorem d484 (C : Ctx P m) : St P x484 y484 73 → False := by
  apply ofCertificate C c484 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x485 := [1471] ++ hL114
def y485 := [13183,9887,9011,8191,7247,6143,6007,5503,4943,4831,4127,3623,2063,1811,1523] ++ hL171
set_option maxHeartbeats 0 in
theorem c485 : windowCertificate [] x485 y485 23521 = true := by
  decide +kernel
theorem d485 (C : Ctx P m) : St P x485 y485 23521 → False := by
  apply ofCertificate C c485 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x486 := [1048447,524287,131071,26161,8191,6007] ++ hL179
def y486 := [1777807,1518827,1153343,1048573,786431,576671,565247,313931,262111,196583,154591,144167,141311,132071,94207,52321,35327,16381,13183,9887,9661,8831,6143] ++ hL281
set_option maxHeartbeats 0 in
theorem c486 : windowCertificate [] x486 y486 1048447 = true := by
  decide +kernel
theorem d486 (C : Ctx P m) : St P x486 y486 1048447 → False := by
  apply ofCertificate C c486 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x487 := [524287,131071,26161,8191,6007] ++ hL179
def y487 := [786431,576671,565247,313931,262111,196583,154591,144167,141311,132071,94207,52321,35327,16381,13183,9887,9661,8831,6143] ++ hL281
set_option maxHeartbeats 0 in
theorem c487 : windowCertificate [(x486, y486, 1048447)] x487 y487 524287 = true := by
  decide +kernel
theorem d487 (C : Ctx P m) : St P x487 y487 524287 → False := by
  apply ofCertificate C c487 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d486 C

def x488 := [524287,154591,26161,8191,6007] ++ hL179
def y488 := [786431,576671,565247,313931,262111,196583,144167,141311,132071,131071,94207,52321,35327,16381,13183,9887,9661,8831,6143] ++ hL281
set_option maxHeartbeats 0 in
theorem c488 : windowCertificate [] x488 y488 524287 = true := by
  decide +kernel
theorem d488 (C : Ctx P m) : St P x488 y488 524287 → False := by
  apply ofCertificate C c488 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x489 := [26161,8191,6007] ++ hL179
def y489 := [52321,35327,16381,13183,9887,9661,8831,6143] ++ hL281
set_option maxHeartbeats 0 in
theorem c489 : windowCertificate [(x487, y487, 524287), (x488, y488, 524287)] x489 y489 52321 = true := by
  decide +kernel
theorem d489 (C : Ctx P m) : St P x489 y489 52321 → False := by
  apply ofCertificate C c489 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d487 C
  · exact d488 C

def x490 := [94207,8191,6007] ++ hL179
def y490 := [79103,48767,39551,35327,35051,26161,16381,13183,9887,9661,8831,6143] ++ hL281
set_option maxHeartbeats 0 in
theorem c490 : windowCertificate [] x490 y490 94207 = true := by
  decide +kernel
theorem d490 (C : Ctx P m) : St P x490 y490 94207 → False := by
  apply ofCertificate C c490 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x491 := [524287,131071,52321,26161,9661,6007] ++ hL179
def y491 := [1518827,1153343,1048573,786431,576671,565247,144167,141311,132071,115931,94207,35327,13183,9887,8831,8191,6143] ++ hL281
set_option maxHeartbeats 0 in
theorem c491 : windowCertificate [] x491 y491 1048573 = true := by
  decide +kernel
theorem d491 (C : Ctx P m) : St P x491 y491 1048573 → False := by
  apply ofCertificate C c491 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x492 := [9661,6007] ++ hL179
def y492 := [13183,9887,8831,8191,6143] ++ hL281
set_option maxHeartbeats 0 in
theorem c492 : windowCertificate [(x491, y491, 1048573)] x492 y492 19321 = true := by
  decide +kernel
theorem d492 (C : Ctx P m) : St P x492 y492 19321 → False := by
  apply ofCertificate C c492 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d491 C

def x493 := [13183,9661,8191] ++ hL179
def y493 := [48767,35327,35051,16381,9887,9011,8831,6143,6007] ++ hL281
set_option maxHeartbeats 0 in
theorem c493 : windowCertificate [] x493 y493 52729 = true := by
  decide +kernel
theorem d493 (C : Ctx P m) : St P x493 y493 52729 → False := by
  apply ofCertificate C c493 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x494 := [9661,8191] ++ hL179
def y494 := [13183,9887,9011,8831,6143,6007] ++ hL281
set_option maxHeartbeats 0 in
theorem c494 : windowCertificate [] x494 y494 9661 = true := by
  decide +kernel
theorem d494 (C : Ctx P m) : St P x494 y494 9661 → False := by
  apply ofCertificate C c494 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x495 := hL179
def y495 := hL281
set_option maxHeartbeats 0 in
theorem c495 : windowCertificate [(x489, y489, 52321), (x490, y490, 94207), (x492, y492, 19321), (x493, y493, 52729), (x494, y494, 9661)] x495 y495 5503 = true := by
  decide +kernel
theorem d495 (C : Ctx P m) : St P x495 y495 5503 → False := by
  apply ofCertificate C c495 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d489 C
  · exact d490 C
  · exact d492 C
  · exact d493 C
  · exact d494 C

def x496 := [26161,15823,9661,8191,6007] ++ hL152
def y496 := [16381,13183,11867,9887,8831,6143,5503] ++ hL281
set_option maxHeartbeats 0 in
theorem c496 : windowCertificate [] x496 y496 52321 = true := by
  decide +kernel
theorem d496 (C : Ctx P m) : St P x496 y496 52321 → False := by
  apply ofCertificate C c496 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x497 := [9661,8191,6007] ++ hL152
def y497 := [15823,13183,11867,9887,8831,6143,5503] ++ hL281
set_option maxHeartbeats 0 in
theorem c497 : windowCertificate [] x497 y497 9661 = true := by
  decide +kernel
theorem d497 (C : Ctx P m) : St P x497 y497 9661 → False := by
  apply ofCertificate C c497 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x498 := [8191,6007] ++ hL152
def y498 := [11867,9887,9661,8831,6143,5503] ++ hL281
set_option maxHeartbeats 0 in
theorem c498 : windowCertificate [] x498 y498 8191 = true := by
  decide +kernel
theorem d498 (C : Ctx P m) : St P x498 y498 8191 → False := by
  apply ofCertificate C c498 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x499 := [6007] ++ hL152
def y499 := [6143,5503] ++ hL281
set_option maxHeartbeats 0 in
theorem c499 : windowCertificate [(x496, y496, 52321), (x497, y497, 9661), (x498, y498, 8191)] x499 y499 6007 = true := by
  decide +kernel
theorem d499 (C : Ctx P m) : St P x499 y499 6007 → False := by
  apply ofCertificate C c499 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d496 C
  · exact d497 C
  · exact d498 C

def x500 := hL114
def y500 := hL274
set_option maxHeartbeats 0 in
theorem c500 : windowCertificate [(x495, y495, 5503), (x499, y499, 6007)] x500 y500 3001 = true := by
  decide +kernel
theorem d500 (C : Ctx P m) : St P x500 y500 3001 → False := by
  apply ofCertificate C c500 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d495 C
  · exact d499 C

def x501 := [262111,28387,8191,1471] ++ hL119
def y501 := [524221,424667,340643,316031,283111,262127,196583,195071,131071,131063,70607,66047,56773,48767,39503,33023,24251,19751,18047,16381,7247,6143,5503,4937,4831,4127,3623,2063,1811,1523] ++ hL170
set_option maxHeartbeats 0 in
theorem c501 : windowCertificate [] x501 y501 524221 = true := by
  decide +kernel
theorem d501 (C : Ctx P m) : St P x501 y501 524221 → False := by
  apply ofCertificate C c501 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x502 := [524287,28387,8191,1471] ++ hL119
def y502 := [528383,424667,340643,316031,283111,262127,262111,196583,195071,131071,131063,70607,66047,56773,48767,39503,33023,24251,19751,18047,16381,7247,6143,5503,4937,4831,4127,3623,2063,1811,1523] ++ hL170
set_option maxHeartbeats 0 in
theorem c502 : windowCertificate [] x502 y502 524287 = true := by
  decide +kernel
theorem d502 (C : Ctx P m) : St P x502 y502 524287 → False := by
  apply ofCertificate C c502 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x503 := [8191,1471] ++ hL119
def y503 := [131063,115061,97007,70607,66047,48767,39503,33023,28387,24251,19751,18047,16381,7247,6143,5503,4937,4831,4127,3623,2063,1811,1523] ++ hL170
set_option maxHeartbeats 0 in
theorem c503 : windowCertificate [] x503 y503 131041 = true := by
  decide +kernel
theorem d503 (C : Ctx P m) : St P x503 y503 131041 → False := by
  apply ofCertificate C c503 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x504 := [154591,131071,69151,8191,4831,2161] ++ hL119
def y504 := [196583,195071,131063,66047,48767,39503,33023,25931,19751,16381,9661,6143,5503,4937,4127,3623,2063,1811,1523,1471] ++ hL170
set_option maxHeartbeats 0 in
theorem c504 : windowCertificate [] x504 y504 154591 = true := by
  decide +kernel
theorem d504 (C : Ctx P m) : St P x504 y504 154591 → False := by
  apply ofCertificate C c504 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x505 := [69151,8191,4831,2161] ++ hL119
def y505 := [131063,66047,48767,39503,33023,25931,19751,16381,9661,6143,5503,4937,4127,3623,2063,1811,1523,1471] ++ hL170
set_option maxHeartbeats 0 in
theorem c505 : windowCertificate [(x504, y504, 154591)] x505 y505 69151 = true := by
  decide +kernel
theorem d505 (C : Ctx P m) : St P x505 y505 69151 → False := by
  apply ofCertificate C c505 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d504 C

def x506 := [16381,8191,5503,2161] ++ hL119
def y506 := [115061,69151,48767,39503,25931,19751,7247,6143,4937,4831,4127,3623,2063,1811,1523,1471] ++ hL170
set_option maxHeartbeats 0 in
theorem c506 : windowCertificate [] x506 y506 131041 = true := by
  decide +kernel
theorem d506 (C : Ctx P m) : St P x506 y506 131041 → False := by
  apply ofCertificate C c506 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x507 := [2161] ++ hL119
def y507 := [4127,3623,2063,1811,1523,1471] ++ hL170
set_option maxHeartbeats 0 in
theorem c507 : windowCertificate [(x505, y505, 69151), (x506, y506, 131041)] x507 y507 4321 = true := by
  decide +kernel
theorem d507 (C : Ctx P m) : St P x507 y507 4321 → False := by
  apply ofCertificate C c507 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d505 C
  · exact d506 C

def x508 := [4831] ++ hL119
def y508 := [4937,4127,3623,2207,2161,2063,1811,1523,1471] ++ hL170
set_option maxHeartbeats 0 in
theorem c508 : windowCertificate [] x508 y508 4831 = true := by
  decide +kernel
theorem d508 (C : Ctx P m) : St P x508 y508 4831 → False := by
  apply ofCertificate C c508 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x509 := hL119
def y509 := hL170
set_option maxHeartbeats 0 in
theorem c509 : windowCertificate [(x501, y501, 524221), (x502, y502, 524287), (x503, y503, 131041), (x507, y507, 4321), (x508, y508, 4831)] x509 y509 823 = true := by
  decide +kernel
theorem d509 (C : Ctx P m) : St P x509 y509 823 → False := by
  apply ofCertificate C c509 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d501 C
  · exact d502 C
  · exact d503 C
  · exact d507 C
  · exact d508 C

def x510 := [190753,155383,131071,19423,8191,5503,823,751,733,607,367] ++ hL73
def y510 := [196583,132071,116537,48767,39503,19751,16381,9011,7283,6143,6007,4937,4397,4127,2063,1523,1213,1031,761,617,563,383,281,257,227,191,151,137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c510 : windowCertificate [] x510 y510 190753 = true := by
  decide +kernel
theorem d510 (C : Ctx P m) : St P x510 y510 190753 → False := by
  apply ofCertificate C c510 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x511 := [262111,155383,131071,19423,8191,5503,823,751,733,607,367] ++ hL73
def y511 := [316031,288383,196583,195071,190753,132071,116537,48767,39503,19751,16381,9011,7283,6143,6007,4937,4397,4127,2063,1523,1213,1031,761,617,563,383,281,257,227,191,151,137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c511 : windowCertificate [] x511 y511 524221 = true := by
  decide +kernel
theorem d511 (C : Ctx P m) : St P x511 y511 524221 → False := by
  apply ofCertificate C c511 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x512 := [19423,8191,5503,823,751,733,607,367] ++ hL73
def y512 := [116537,48767,39503,19751,16381,9011,7283,6143,6007,4937,4397,4127,2063,1523,1213,1031,761,617,563,383,281,257,227,191,151,137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c512 : windowCertificate [(x510, y510, 190753), (x511, y511, 524221)] x512 y512 77689 = true := by
  decide +kernel
theorem d512 (C : Ctx P m) : St P x512 y512 77689 → False := by
  apply ofCertificate C c512 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d510 C
  · exact d511 C

def x513 := [5503,823,751,733,607,367] ++ hL73
def y513 := [4937,4397,4127,2063,1523,1213,1031,761,617,563,383,281,257,227,191,151,137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c513 : windowCertificate [(x512, y512, 77689)] x513 y513 5503 = true := by
  decide +kernel
theorem d513 (C : Ctx P m) : St P x513 y513 5503 → False := by
  apply ofCertificate C c513 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d512 C

def x514 := [131071,19423,8191,6007,823,751,733,607,367] ++ hL73
def y514 := [144167,131063,116537,66047,48767,39503,33023,19751,16381,7283,6143,5503,4937,4397,4127,2063,1523,1213,1031,761,617,563,383,281,257,227,191,151,137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c514 : windowCertificate [] x514 y514 131071 = true := by
  decide +kernel
theorem d514 (C : Ctx P m) : St P x514 y514 131071 → False := by
  apply ofCertificate C c514 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x515 := [8191,6007,823,751,733,607,367] ++ hL73
def y515 := [7283,6143,5503,4937,4397,4127,2063,1523,1213,1031,761,617,563,383,281,257,227,191,151,137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c515 : windowCertificate [(x514, y514, 131071)] x515 y515 16381 = true := by
  decide +kernel
theorem d515 (C : Ctx P m) : St P x515 y515 16381 → False := by
  apply ofCertificate C c515 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d514 C

def x516 := [607,367] ++ hL73
def y516 := [617,563,383,281,257,227,191,151,137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c516 : windowCertificate [(x513, y513, 5503), (x515, y515, 16381)] x516 y516 607 = true := by
  decide +kernel
theorem d516 (C : Ctx P m) : St P x516 y516 607 → False := by
  apply ofCertificate C c516 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d513 C
  · exact d515 C

def x517 := hL73
def y517 := [137,113,37,17,3]
set_option maxHeartbeats 0 in
theorem c517 : windowCertificate [(x485, y485, 23521), (x500, y500, 3001), (x509, y509, 823), (x516, y516, 607)] x517 y517 127 = true := by
  decide +kernel
theorem d517 (C : Ctx P m) : St P x517 y517 127 → False := by
  apply ofCertificate C c517 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d485 C
  · exact d500 C
  · exact d509 C
  · exact d516 C

def x518 := hL40
def y518 := [37,17,3]
set_option maxHeartbeats 0 in
theorem c518 : windowCertificate [(x517, y517, 127)] x518 y518 93 = true := by
  decide +kernel
theorem d518 (C : Ctx P m) : St P x518 y518 93 → False := by
  apply ofCertificate C c518 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d517 C

def x519 := [103] ++ hL29
def y519 := [113,71,47,37,17,3]
set_option maxHeartbeats 0 in
theorem c519 : windowCertificate [] x519 y519 103 = true := by
  decide +kernel
theorem d519 (C : Ctx P m) : St P x519 y519 103 → False := by
  apply ofCertificate C c519 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x520 := hL18
def y520 := [37,17,3]
set_option maxHeartbeats 0 in
theorem c520 : windowCertificate [(x518, y518, 93), (x519, y519, 103)] x520 y520 23 = true := by
  decide +kernel
theorem d520 (C : Ctx P m) : St P x520 y520 23 → False := by
  apply ofCertificate C c520 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d518 C
  · exact d519 C

def x521 := [47,43,37] ++ hL9
def y521 := [71,23,17,3]
set_option maxHeartbeats 0 in
theorem c521 : windowCertificate [] x521 y521 47 = true := by
  decide +kernel
theorem d521 (C : Ctx P m) : St P x521 y521 47 → False := by
  apply ofCertificate C c521 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x522 := [37] ++ hL9
def y522 := [23,17,3]
set_option maxHeartbeats 0 in
theorem c522 : windowCertificate [(x521, y521, 47)] x522 y522 37 = true := by
  decide +kernel
theorem d522 (C : Ctx P m) : St P x522 y522 37 → False := by
  apply ofCertificate C c522 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d521 C

def x523 := hL9
def y523 := [37,23,17,3]
set_option maxHeartbeats 0 in
theorem c523 : windowCertificate [] x523 y523 37 = true := by
  decide +kernel
theorem d523 (C : Ctx P m) : St P x523 y523 37 → False := by
  apply ofCertificate C c523 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x524 := [23] ++ hL0
def y524 := [29,19,17,3]
set_option maxHeartbeats 0 in
theorem c524 : windowCertificate [] x524 y524 23 = true := by
  decide +kernel
theorem d524 (C : Ctx P m) : St P x524 y524 23 → False := by
  apply ofCertificate C c524 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x525 := hL0
def y525 := [3]
set_option maxHeartbeats 0 in
theorem c525 : windowCertificate [(x34, y34, 37), (x426, y426, 43), (x466, y466, 47), (x483, y483, 73), (x484, y484, 73), (x520, y520, 23), (x522, y522, 37), (x523, y523, 37), (x524, y524, 23)] x525 y525 13 = true := by
  decide +kernel
theorem d525 (C : Ctx P m) : St P x525 y525 13 → False := by
  apply ofCertificate C c525 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d34 C
  · exact d426 C
  · exact d466 C
  · exact d483 C
  · exact d484 C
  · exact d520 C
  · exact d522 C
  · exact d523 C
  · exact d524 C

def x526 := [23,19,11,7,5,61,31]
def y526 := [17,13,3]
set_option maxHeartbeats 0 in
theorem c526 : windowCertificate [] x526 y526 23 = true := by
  decide +kernel
theorem d526 (C : Ctx P m) : St P x526 y526 23 → False := by
  apply ofCertificate C c526 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x527 := [11,7,5,61,31]
def y527 := [17,13,3]
set_option maxHeartbeats 0 in
theorem c527 : windowCertificate [(x526, y526, 23)] x527 y527 11 = true := by
  decide +kernel
theorem d527 (C : Ctx P m) : St P x527 y527 11 → False := by
  apply ofCertificate C c527 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d526 C

def x528 := [17,13,7,5,61,31]
def y528 := [11,3]
set_option maxHeartbeats 0 in
theorem c528 : windowCertificate [] x528 y528 17 = true := by
  decide +kernel
theorem d528 (C : Ctx P m) : St P x528 y528 17 → False := by
  apply ofCertificate C c528 (by decide)
  exact fun _ _ _ h => (List.not_mem_nil h).elim

def x529 := [7,5,61,31]
def y529 := [11,3]
set_option maxHeartbeats 0 in
theorem c529 : windowCertificate [(x528, y528, 17)] x529 y529 13 = true := by
  decide +kernel
theorem d529 (C : Ctx P m) : St P x529 y529 13 → False := by
  apply ofCertificate C c529 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d528 C

def x530 := [61,31]
def y530 := [3]
set_option maxHeartbeats 0 in
theorem c530 : windowCertificate [(x525, y525, 13), (x527, y527, 11), (x529, y529, 13)] x530 y530 5 = true := by
  decide +kernel
theorem d530 (C : Ctx P m) : St P x530 y530 5 → False := by
  apply ofCertificate C c530 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d525 C
  · exact d527 C
  · exact d529 C

def x531 := [61,31]
def y531 := [3]
set_option maxHeartbeats 0 in
theorem c531 : windowCertificate [(x530, y530, 5)] x531 y531 3 = true := by
  decide +kernel
theorem d531 (C : Ctx P m) : St P x531 y531 3 → False := by
  apply ofCertificate C c531 (by decide)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d530 C

end CoreHighSearch


namespace Erdos1052ThreeFiveWhole

theorem dbl {a k : ℕ} (h0 : a % k = 0) (h1 : a % (2 * k) ≠ k) : a % (2 * k) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [show k * (2 * s) = 2 * k * s by ring]
    exact Nat.mul_mod_right _ _
  · exfalso
    apply h1
    rw [show k * (2 * s + 1) = k + 2 * k * s by ring, Nat.add_mul_mod_self_left]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Nat.mod_eq_of_lt (by omega)

theorem v2_split {a : ℕ}
    (hs : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d)
    (hf : ∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), a % (2 * d) ≠ d) (h16 : a % 16 = 0) : 1048576 ∣ a := by
  have e1 := dbl (k := 16) h16 (hs 16 (by norm_num) (by norm_num) (by decide))
  have e2 := dbl (k := 32) e1 (hs 32 (by norm_num) (by norm_num) (by decide))
  have e3 := dbl (k := 64) e2 (hs 64 (by norm_num) (by norm_num) (by decide))
  have e4 := dbl (k := 128) e3 (hs 128 (by norm_num) (by norm_num) (by decide))
  have e5 := dbl (k := 256) e4 (hs 256 (by norm_num) (by norm_num) (by decide))
  have e6 := dbl (k := 512) e5 (hf 512 (by simp))
  have e7 := dbl (k := 1024) e6 (hf 1024 (by simp))
  have e8 := dbl (k := 2048) e7 (hf 2048 (by simp))
  have e9 := dbl (k := 4096) e8 (hf 4096 (by simp))
  have e10 := dbl (k := 8192) e9 (hf 8192 (by simp))
  have e11 := dbl (k := 16384) e10 (hf 16384 (by simp))
  have e12 := dbl (k := 32768) e11 (hf 32768 (by simp))
  have e13 := dbl (k := 65536) e12 (hf 65536 (by simp))
  have e14 := dbl (k := 131072) e13 (hf 131072 (by simp))
  have e15 := dbl (k := 262144) e14 (hf 262144 (by simp))
  have e16 := dbl (k := 524288) e15 (hf 524288 (by simp))
  exact Nat.dvd_of_mod_eq_zero e16

end Erdos1052ThreeFiveWhole

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hS he hm hsmall hdyadic _ => ?_⟩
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
  norm_num only [show (3 : ℕ) ^ 5 = 243 by norm_num,
    show (1 : ℕ) + 243 = 244 by norm_num] at E
  have h3not : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    simp
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 n) with heven | hodd
  · by_cases h16 : padicValNat 2 n % 16 = 0
    · have hbig := Erdos1052ThreeFiveWhole.v2_split hsmall hdyadic h16
      obtain ⟨P, C, hst⟩ := CoreHighSearch.initial h hS he (by omega) hbig
      exact (CoreHighSearch.d531 C hst).elim
    · exact (Erdos1052ThreeFiveLowEvenCancellation.excluded_low_even heven h16
        (by omega : 128 ≤ padicValNat 2 n) hP h3not E).elim
  · exact (Erdos1052ThreeFiveOddCancellation.excluded_branch hodd
      (by omega : 128 ≤ padicValNat 2 n) hP h3not E).elim
