import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1

/-!
For each possible prime-power prefix of an odd primitive abundant integer,
we compare lower bounds for its remaining prime factors against the size and
abundance conditions. Complete intervals of subset sums extend on adjoining
a prime power. For a small excess above twice the integer, divisibility by the
sum of divisors of the prefix restricts the remaining product to an explicit
residue class. A finite enumeration checks that these conditions cover every
case with twelve distinct prime factors.
-/

open ArithmeticFunction

namespace OMA.WeirdSeven

def Cover (D : Finset ℕ) (L H : ℕ) : Prop :=
  ∀ z, L ≤ z → z ≤ H → ∃ T ⊆ D, T.sum id = z

theorem Cover.mono {D D' : Finset ℕ} {L H : ℕ}
    (h : Cover D L H) (hsub : D ⊆ D') : Cover D' L H := by
  intro z hl hh
  obtain ⟨T, hT, hsum⟩ := h z hl hh
  exact ⟨T, hT.trans hsub, hsum⟩

theorem Cover.extend {D : Finset ℕ} {L H a : ℕ}
    (h : Cover D L H) (hfresh : a ∉ D) (hLH : L ≤ H)
    (hgap : a ≤ H - L + 1) : Cover (insert a D) L (H + a) := by
  intro z hl hh
  by_cases hlow : z ≤ H
  · exact h.mono (Finset.subset_insert a D) z hl hlow
  · obtain ⟨T, hT, hsum⟩ := h (z - a) (by omega) (by omega)
    have hnot : a ∉ T := fun ha => hfresh (hT ha)
    refine ⟨insert a T, Finset.insert_subset_insert _ hT, ?_⟩
    rw [Finset.sum_insert hnot, hsum, id_eq]
    omega

theorem pseudoOfExcessCover {D : Finset ℕ} {L H n E : ℕ} (hn : 0 < n)
    (hD : D ⊆ n.properDivisors) (h : Cover D L H)
    (hs : sigma 1 n = 2 * n + E) (hl : L ≤ E) (hh : E ≤ H) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := h E hl hh
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff (hT.trans hD) (f := id)
  rw [hsum] at hcomp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  simp only [id_eq] at hcomp
  omega

def coverGaps (width : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => decide (a ≤ width) && coverGaps (width + a) as

theorem Cover.extendList {D : Finset ℕ} {L H : ℕ} (h : Cover D L H) (hLH : L ≤ H)
    (as : List ℕ) (hd : as.Nodup) (hfresh : ∀ a ∈ as, a ∉ D)
    (hg : coverGaps (H - L + 1) as = true) :
    Cover (D ∪ as.toFinset) L (H + as.sum) := by
  induction as generalizing D H with
  | nil => simpa using h
  | cons a as ih =>
    rcases List.nodup_cons.mp hd with ⟨ha, hnd⟩
    have hag := hfresh a (by simp)
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hstep := h.extend hag hLH hg.1
    have hmore := ih hstep (by omega) hnd (fun x hx hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact ha hx
      · exact hfresh x (List.mem_cons_of_mem _ hx) hmem) (by
        rw [show H + a - L + 1 = H - L + 1 + a by omega]
        exact hg.2)
    simpa [Finset.insert_union, Finset.union_insert, Nat.add_assoc] using hmore

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

private def seedBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let bits := seedBits ds
      bits ||| (bits <<< d)

private theorem seedBits_sound {ds : List ℕ} (hd : ds.Nodup) {z : ℕ}
    (hz : (seedBits ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hnd⟩
    simp only [seedBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with hold | ⟨hle, hnew⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hsum⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hsum]
      omega

private theorem seedCover_by_bits (ds : List ℕ) (L H : ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1) :
    Cover ds.toFinset L H := by
  intro z hL hH
  apply seedBits_sound hd
  have hv := congrArg (fun w : ℕ => w.testBit (z-L)) hb
  have hindex : z-L < H-L+1 := by omega
  simpa [hindex, show L + (z-L) = z by omega] using hv

private theorem seed_full_cover (n L H : ℕ) (ds extra : List ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1)
    (hLH : L ≤ H) (hex : extra.Nodup)
    (hf : (extra.all fun a => decide (a ∉ ds)) = true)
    (hg : coverGaps (H-L+1) extra = true)
    (hdiv : ((ds ++ extra).all fun d => decide (n % d = 0 ∧ d < n)) = true) :
    Cover n.properDivisors L (H + extra.sum) := by
  apply ((seedCover_by_bits ds L H hd hb).extendList hLH extra hex
    (fun a ha hmem => (of_decide_eq_true <| List.all_eq_true.mp hf a ha) (List.mem_toFinset.mp hmem)) hg).mono
  intro d h
  have hh : d ∈ ds ++ extra := by simpa using h
  obtain ⟨hmod, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hh)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

private theorem seed_sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)

private theorem seed_sigma_calc (r s : ℕ) (hr : r.Prime) (hs : s.Prime)
    (c1 : Nat.Coprime 99 r) (c2 : Nat.Coprime (99*r) s) :
    sigma 1 (99*r*s) = 156*(r+1)*(s+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    show 99 = 9*11 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 11),
    show 9 = 3^2 by decide, sigma_one_apply_prime_pow Nat.prime_three,
    seed_sigma_prime (by decide : Nat.Prime 11), seed_sigma_prime hr, seed_sigma_prime hs]
  rfl

theorem seed_13_17 : Cover (Nat.properDivisors 21879) 36 (39312 - 21879 - 36) := by
  exact seed_full_cover 21879 36 90 [1, 3, 9, 11, 13, 17, 33, 39]
    [51, 99, 117, 143, 153, 187, 221, 429, 561, 663, 1287, 1683, 1989, 2431, 7293]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_17 : sigma 1 21879 = 39312 :=
  seed_sigma_calc 13 17 (by decide) (by decide) (by decide) (by decide)

theorem seed_13_19 : Cover (Nat.properDivisors 24453) 39 (43680 - 24453 - 39) := by
  exact seed_full_cover 24453 39 146 [1, 3, 9, 11, 13, 19, 33, 39, 57]
    [99, 117, 143, 171, 209, 247, 429, 627, 741, 1287, 1881, 2223, 2717, 8151]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_19 : sigma 1 24453 = 43680 :=
  seed_sigma_calc 13 19 (by decide) (by decide) (by decide) (by decide)

theorem seed_13_23 : Cover (Nat.properDivisors 29601) 42 (52416 - 29601 - 42) := by
  exact seed_full_cover 29601 42 159 [1, 3, 9, 11, 13, 23, 33, 39, 69]
    [99, 117, 143, 207, 253, 299, 429, 759, 897, 1287, 2277, 2691, 3289, 9867]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_23 : sigma 1 29601 = 52416 :=
  seed_sigma_calc 13 23 (by decide) (by decide) (by decide) (by decide)

theorem seed_13_29 : Cover (Nat.properDivisors 37323) 36 (65520 - 37323 - 36) := by
  exact seed_full_cover 37323 36 189 [1, 3, 9, 11, 13, 29, 33, 39, 87]
    [99, 117, 143, 261, 319, 377, 429, 957, 1131, 1287, 2871, 3393, 4147, 12441]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_29 : sigma 1 37323 = 65520 :=
  seed_sigma_calc 13 29 (by decide) (by decide) (by decide) (by decide)

theorem seed_17_19 : Cover (Nat.properDivisors 31977) 36 (56160 - 31977 - 36) := by
  exact seed_full_cover 31977 36 165 [1, 3, 9, 11, 17, 19, 33, 51, 57]
    [99, 153, 171, 187, 209, 323, 561, 627, 969, 1683, 1881, 2907, 3553, 10659]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_17_19 : sigma 1 31977 = 56160 :=
  seed_sigma_calc 17 19 (by decide) (by decide) (by decide) (by decide)

theorem seed_17_23 : Cover (Nat.properDivisors 38709) 59 (67392 - 38709 - 59) := by
  exact seed_full_cover 38709 59 158 [1, 3, 9, 11, 17, 23, 33, 51, 69]
    [99, 153, 187, 207, 253, 391, 561, 759, 1173, 1683, 2277, 3519, 4301, 12903]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_17_23 : sigma 1 38709 = 67392 :=
  seed_sigma_calc 17 23 (by decide) (by decide) (by decide) (by decide)

theorem seed_19_23 : Cover (Nat.properDivisors 43263) 75 (74880 - 43263 - 75) := by
  exact seed_full_cover 43263 75 249 [1, 3, 9, 11, 19, 23, 33, 57, 69, 99]
    [171, 207, 209, 253, 437, 627, 759, 1311, 1881, 2277, 3933, 4807, 14421]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_19_23 : sigma 1 43263 = 74880 :=
  seed_sigma_calc 19 23 (by decide) (by decide) (by decide) (by decide)

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

def factValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => p^e * factValue t

def geom (p : ℕ) (e : ℕ) : ℕ := ∑ i ∈ Finset.range (e+1), p^i

def factSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => geom p e * factSigma t

def factValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_) :: t => decide p.Prime && decide (p.Coprime (factValue t)) && factValid t

theorem sigmaFact (fs : List (ℕ × ℕ)) (h : factValid fs = true) :
    sigma 1 (factValue fs) = factSigma fs := by
  induction fs with
  | nil => simp [factValue, factSigma]
  | cons pe t ih =>
    obtain ⟨p,e⟩ := pe
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [factValue, factSigma, isMultiplicative_sigma.map_mul_of_coprime (h.1.2.pow_left e),
      sigma_one_apply_prime_pow h.1.1, geom, ih h.2]

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

def raiseShell (p a u : ℕ) : Finset ℕ :=
  insert (p^a*u) (u.properDivisors.image (p^(a+1) * ·))

private theorem nextPower_not_dvd {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    ¬ p^(a+1) ∣ p^a*u := by
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  exact hu

theorem raiseShell_notMem_image {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    p^a*u ∉ u.properDivisors.image (p^(a+1) * ·) := by
  rintro h
  obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
  exact nextPower_not_dvd hp hu ⟨x, heq.symm⟩

theorem raiseShell_disjoint {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    Disjoint (p^a*u).properDivisors (raiseShell p a u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hnew
  rcases Finset.mem_insert.mp hnew with rfl | hi
  · exact Nat.self_notMem_properDivisors hx
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact nextPower_not_dvd hp hu ((Nat.dvd_mul_right _ _).trans (Nat.mem_properDivisors.mp hx).1)

theorem raiseShell_union {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (p*(p^a*u)).properDivisors = (p^a*u).properDivisors ∪ raiseShell p a u := by
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun heq => hu (heq ▸ dvd_zero _))
  have hk : 0 < p^a*u := Nat.mul_pos (pow_pos hp.pos _) hu0
  have hraise : p*(p^a*u) = p^(a+1)*u := by ring
  have hasc : p^a*u < p^(a+1)*u := by
    rw [← hraise]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
  have hbase : p^a*u ∣ p^(a+1)*u := Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) dvd_rfl
  rw [hraise]
  ext x
  constructor
  · intro hx
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨d,v,hd,hv,rfl⟩ := Nat.dvd_mul.mp hdiv
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    by_cases hle : i ≤ a
    · have hdk := Nat.mul_dvd_mul (Nat.pow_dvd_pow p hle) hv
      by_cases heq : p^i*v = p^a*u
      · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl heq))
      · exact Finset.mem_union_left _ (Nat.mem_properDivisors.mpr ⟨hdk, lt_of_le_of_ne (Nat.le_of_dvd hk hdk) heq⟩)
    · have hi' : i = a+1 := by omega
      subst i
      exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨v, Nat.mem_properDivisors.mpr ⟨hv, Nat.lt_of_mul_lt_mul_left hlt⟩, rfl⟩)))
  · intro hx
    rcases Finset.mem_union.mp hx with hold | hnew
    · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hold
      exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hbase, hlt.trans hasc⟩
    · rcases Finset.mem_insert.mp hnew with rfl | hscaled
      · exact Nat.mem_properDivisors.mpr ⟨hbase, hasc⟩
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hscaled
        obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hv
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl hdiv,
          (Nat.mul_lt_mul_left (pow_pos hp.pos _)).mpr hlt⟩

private theorem properSum_eq_sigmaSub (n : ℕ) : n.properDivisors.sum id = sigma 1 n - n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simp

theorem raiseShell_sum {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (sigma 1 (p^a*u) - p^a*u) + (raiseShell p a u).sum id =
      sigma 1 (p*(p^a*u)) - p*(p^a*u) := by
  rw [← properSum_eq_sigmaSub, ← properSum_eq_sigmaSub, raiseShell_union hp hu,
    Finset.sum_union (raiseShell_disjoint hp hu)]

theorem raiseShell_sum_eq_sub {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (raiseShell p a u).sum id =
      sigma 1 (p*(p^a*u)) - p*(p^a*u) - (sigma 1 (p^a*u) - p^a*u) := by
  have h := raiseShell_sum (a := a) hp hu
  omega

theorem raiseShell_sum_formula {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (raiseShell p a u).sum id = p^a*u + p^(a+1)*(sigma 1 u - u) := by
  rw [raiseShell, Finset.sum_insert (raiseShell_notMem_image hp hu),
    Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq),
    ← properSum_eq_sigmaSub, Finset.mul_sum]
  rfl

theorem Cover.raiseExponent {p a u L : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u)
    (h : Cover (p^a*u).properDivisors L (sigma 1 (p^a*u) - p^a*u - L))
    (hLH : L ≤ sigma 1 (p^a*u) - p^a*u - L) (as : List ℕ) (hd : as.Nodup)
    (hs : as.toFinset = raiseShell p a u)
    (hg : coverGaps (sigma 1 (p^a*u) - p^a*u - L - L + 1) as = true) :
    Cover (p*(p^a*u)).properDivisors L (sigma 1 (p*(p^a*u)) - p*(p^a*u) - L) := by
  have hsum : (raiseShell p a u).sum id = as.sum := by simpa [← hs] using List.sum_toFinset id hd
  have hfresh : ∀ x ∈ as, x ∉ (p^a*u).properDivisors := by
    intro x hx hold
    exact Finset.disjoint_left.mp (raiseShell_disjoint hp hu) hold (hs ▸ List.mem_toFinset.mpr hx)
  have hcover := h.extendList hLH as hd hfresh hg
  rw [hs, ← raiseShell_union hp hu] at hcover
  have hsums := raiseShell_sum (a := a) hp hu
  rw [hsum] at hsums
  convert hcover using 1
  omega

end OMA.WeirdSeven

open ArithmeticFunction
open scoped Pointwise

namespace OMA.WeirdSeven

def firstFourDivs : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p,e)::fs => ((Finset.range (e+1)).image (p^·)) * firstFourDivs fs

theorem firstFourDivs_eq {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    firstFourDivs fs = (factValue fs).divisors := by
  induction fs with
  | nil => simp [firstFourDivs, factValue]
  | cons x fs ih =>
    obtain ⟨p,e⟩ := x
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [firstFourDivs, factValue, Nat.divisors_mul, ih hv.2, Nat.divisors_prime_pow hv.1.1,
      Finset.map_eq_image, Function.Embedding.coeFn_mk]

def firstFourShell (p e : ℕ) (fs : List (ℕ × ℕ)) : Finset ℕ :=
  let u := factValue fs
  insert (p^e * u) (((firstFourDivs fs).erase u).image (p^(e+1) * ·))

private theorem firstFourShell_eq {p e : ℕ} {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    firstFourShell p e fs = raiseShell p e (factValue fs) := by
  rw [firstFourShell, raiseShell, firstFourDivs_eq hv]
  congr 2
  ext x
  simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hne, hd, hn⟩
    exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩
  · rintro ⟨hd, hlt⟩
    exact ⟨hlt.ne, hd, by omega⟩

def firstFourDivList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs => (List.range (e+1)).flatMap fun i => (firstFourDivList fs).map ((p^i) * ·)

private theorem firstFourDivList_eq (fs : List (ℕ × ℕ)) :
    (firstFourDivList fs).toFinset = firstFourDivs fs := by
  induction fs with
  | nil => simp [firstFourDivList, firstFourDivs]
  | cons x fs ih =>
    obtain ⟨p,e⟩ := x
    ext k
    simp only [firstFourDivList, firstFourDivs, List.mem_toFinset, List.mem_flatMap,
      List.mem_range, List.mem_map, Finset.mem_mul, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, y, hy, heq⟩
      exact ⟨_, ⟨i,hi,rfl⟩,y, ih ▸ List.mem_toFinset.mpr hy, heq⟩
    · rintro ⟨x, ⟨i, hi, rfl⟩, y, hy, heq⟩
      exact ⟨i,hi,y,List.mem_toFinset.mp (ih.symm ▸ hy),heq⟩

def firstFourShellList (p e : ℕ) (fs : List (ℕ × ℕ)) : List ℕ :=
  let u := factValue fs
  let ds := (firstFourDivList fs).filter (fun d => d != u)
  ((p^e*u :: ds.map (p^(e+1)*·)).dedup).insertionSort (· ≤ ·)

private theorem firstFourShellList_nd (p e : ℕ) (fs : List (ℕ × ℕ)) :
    (firstFourShellList p e fs).Nodup :=
  (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _)

private theorem firstFourShellList_eq (p e : ℕ) (fs : List (ℕ × ℕ)) :
    (firstFourShellList p e fs).toFinset = firstFourShell p e fs := by
  ext x
  simp only [firstFourShellList, firstFourShell, List.mem_toFinset, List.mem_insertionSort,
    List.mem_dedup, List.mem_cons, List.mem_map, List.mem_filter, bne_iff_ne, Finset.mem_insert,
    Finset.mem_image, Finset.mem_erase, ← firstFourDivList_eq fs, List.mem_toFinset]
  grind

theorem firstFourShellList_spec (p e : ℕ) {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    (firstFourShellList p e fs).Nodup ∧
    (firstFourShellList p e fs).toFinset = raiseShell p e (factValue fs) :=
  ⟨firstFourShellList_nd _ _ _, (firstFourShellList_eq _ _ _).trans (firstFourShell_eq hv)⟩

def firstFourRaises (p : ℕ) (fs : List (ℕ × ℕ)) (L e : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
      let S := geom p e * factSigma fs - p^e * factValue fs
      decide (L ≤ S - L) && coverGaps (S - L - L + 1) (firstFourShellList p e fs) &&
        firstFourRaises p fs L (e+1) n

def firstFourPhase (p : ℕ) (fs : List (ℕ × ℕ)) (L start target : ℕ) : Bool :=
  decide (start ≤ target) && factValid ((p,0)::fs) && firstFourRaises p fs L start (target-start)

private def FourSym (n L : ℕ) : Prop :=
  Cover n.properDivisors L (sigma 1 n - n - L)

private theorem firstFourRaises_sound {p L : ℕ} {fs : List (ℕ × ℕ)}
    (hv : factValid ((p,0)::fs) = true) (e n : ℕ)
    (hcheck : firstFourRaises p fs L e n = true) (hc : FourSym (p^e * factValue fs) L) :
    FourSym (p^(e+n) * factValue fs) L := by
  induction n generalizing e with
  | zero => simpa using hc
  | succ n ih =>
    simp only [firstFourRaises, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hv' : factValid ((p,e)::fs) = true := hv
    have sig := sigmaFact ((p,e)::fs) hv'
    simp only [factValue, factSigma] at sig
    have hh := hv
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨hp, hcop⟩, ht⟩ := hh
    have hu := hp.coprime_iff_not_dvd.mp hcop
    have hshell := (firstFourShellList_eq p e fs).trans (firstFourShell_eq ht)
    have next := Cover.raiseExponent (a := e) hp hu hc (by rw [sig]; exact hcheck.1.1)
      (firstFourShellList p e fs) (firstFourShellList_nd p e fs) hshell
      (by simpa only [sig] using hcheck.1.2)
    have next' : FourSym (p^(e+1)*factValue fs) L := by
      rw [pow_succ, Nat.mul_comm (p^e) p, Nat.mul_assoc]
      exact next
    simpa [show e+(n+1) = (e+1)+n by omega] using ih (e+1) hcheck.2 next'

private theorem firstFourPhase_sound {p L start target : ℕ} {fs : List (ℕ × ℕ)}
    (hcheck : firstFourPhase p fs L start target = true)
    (h : FourSym (p^start * factValue fs) L) : FourSym (p^target * factValue fs) L := by
  simp only [firstFourPhase, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hres := firstFourRaises_sound hcheck.1.2 start (target-start) hcheck.2 h
  simpa only [Nat.add_sub_of_le hcheck.1.1] using hres

def firstFourLower : ℕ → ℕ → ℕ
  | 13,17 => 36
  | 13,19 => 39
  | 13,23 => 42
  | 13,29 => 36
  | 17,19 => 36
  | 17,23 => 59
  | 19,23 => 75
  | _,_ => 0

abbrev FirstFourSeed (r s : ℕ) : Prop :=
  (r = 13 ∧ s = 17) ∨ (r = 13 ∧ s = 19) ∨ (r = 13 ∧ s = 23) ∨
  (r = 13 ∧ s = 29) ∨ (r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23)

private theorem firstFourSeed_cover {r s : ℕ} (hs : FirstFourSeed r s) :
    FourSym (3^2*11*r*s) (firstFourLower r s) := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show 3^2*11*13*17 = 21879 by decide, show firstFourLower 13 17 = 36 by decide, FourSym, seedSigma_13_17]; exact seed_13_17
  · rw [show 3^2*11*13*19 = 24453 by decide, show firstFourLower 13 19 = 39 by decide, FourSym, seedSigma_13_19]; exact seed_13_19
  · rw [show 3^2*11*13*23 = 29601 by decide, show firstFourLower 13 23 = 42 by decide, FourSym, seedSigma_13_23]; exact seed_13_23
  · rw [show 3^2*11*13*29 = 37323 by decide, show firstFourLower 13 29 = 36 by decide, FourSym, seedSigma_13_29]; exact seed_13_29
  · rw [show 3^2*11*17*19 = 31977 by decide, show firstFourLower 17 19 = 36 by decide, FourSym, seedSigma_17_19]; exact seed_17_19
  · rw [show 3^2*11*17*23 = 38709 by decide, show firstFourLower 17 23 = 59 by decide, FourSym, seedSigma_17_23]; exact seed_17_23
  · rw [show 3^2*11*19*23 = 43263 by decide, show firstFourLower 19 23 = 75 by decide, FourSym, seedSigma_19_23]; exact seed_19_23

def firstFourCheck (r s a b c d : ℕ) : Bool :=
  let L := firstFourLower r s
  decide (FirstFourSeed r s) &&
    firstFourPhase 3 [(11,1),(r,1),(s,1)] L 2 a &&
    firstFourPhase 11 [(3,a),(r,1),(s,1)] L 1 b &&
    firstFourPhase r [(3,a),(11,b),(s,1)] L 1 c &&
    firstFourPhase s [(3,a),(11,b),(r,c)] L 1 d

theorem firstFourCheck_sound {r s a b c d : ℕ}
    (h : firstFourCheck r s a b c d = true) :
    let k := 3^a*11^b*r^c*s^d
    let L := firstFourLower r s
    Cover k.properDivisors L (sigma 1 k - k - L) := by
  change FourSym (3^a*11^b*r^c*s^d) _
  simp only [firstFourCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hseed,h3⟩,h11⟩,hr⟩,hs⟩ := h
  have base := firstFourSeed_cover hseed
  have v3 := firstFourPhase_sound h3 (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using base)
  have v11 := firstFourPhase_sound h11 (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using v3)
  have vr := firstFourPhase_sound hr (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using v11)
  have vs := firstFourPhase_sound hs (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using vr)
  simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using vs

end OMA.WeirdSeven

namespace OMA.WeirdSeven

def GrowSeed (m p L : ℕ) : Prop :=
  1 ≤ L ∧ 2*L ≤ m.properDivisors.sum id ∧ ∃ xs : List ℕ,
    xs.Nodup ∧ (∀ x ∈ xs, x ∈ (p*m).properDivisors ∧ x ∉ m.properDivisors) ∧
    coverGaps (m.properDivisors.sum id-2*L+1) xs = true ∧
    p*m ≤ 2*(m.properDivisors.sum id-2*L+1+xs.sum)

end OMA.WeirdSeven

namespace OMA.WeirdSeven

theorem scaledProperMem {D x m : ℕ} (hD : 0 < D) :
    D*x ∈ (D*m).properDivisors ↔ x ∈ m.properDivisors := by
  rw [Nat.mem_properDivisors, Nat.mem_properDivisors,
    Nat.mul_dvd_mul_iff_left hD, Nat.mul_lt_mul_left hD]

theorem scaledProperSum {D m : ℕ} (hD : 0 < D) :
    D*(m.properDivisors.sum id) ≤ (D*m).properDivisors.sum id := by
  have hs : m.properDivisors.image (D * ·) ⊆ (D*m).properDivisors := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact (scaledProperMem hD).mpr hv
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  rw [Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hD heq)] at h
  simpa only [id_eq, Finset.mul_sum] using h

theorem doubleLeOfProper {x n : ℕ} (hx : x ∈ n.properDivisors) : 2*x ≤ n := by
  have hn := (Nat.mem_properDivisors.mp hx).2
  obtain ⟨c,hc,rfl⟩ := (Nat.mem_properDivisors_iff_exists (by omega : n ≠ 0)).mp hx
  rw [mul_comm x]
  exact Nat.mul_le_mul_right x hc

end OMA.WeirdSeven

namespace OMA.WeirdSeven

theorem coverGaps_scale {W W' D : ℕ} {as : List ℕ} (hg : coverGaps W as = true)
    (hw : D*W ≤ W') : coverGaps W' (as.map (D * ·)) = true := by
  induction as generalizing W W' with
  | nil => rfl
  | cons a as ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [List.map_cons, coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(Nat.mul_le_mul_left D hg.1).trans hw,
      ih hg.2 (by rw [Nat.mul_add]; exact Nat.add_le_add_right hw _)⟩

theorem coverGaps_of_bound {W : ℕ} {bs : List ℕ} (hb : ∀ b ∈ bs, b ≤ W) :
    coverGaps W bs = true := by
  induction bs generalizing W with
  | nil => rfl
  | cons b bs ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb b (.head _), ih (fun y hy => (hb y (.tail _ hy)).trans (Nat.le_add_right _ _))⟩

theorem coverGaps_suffix {W : ℕ} {as bs : List ℕ} (has : coverGaps W as = true)
    (hb : ∀ b ∈ bs, b ≤ W+as.sum) : coverGaps W (as++bs) = true := by
  induction as generalizing W with
  | nil => exact coverGaps_of_bound (by simpa using hb)
  | cons a as ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at has
    simp only [List.cons_append, coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨has.1, ih has.2 (by simpa [Nat.add_assoc] using hb)⟩

theorem Cover.extendFinset {A B : Finset ℕ} {L H : ℕ} (h : Cover A L H)
    (hLH : L ≤ H) (hfresh : Disjoint A B) (hb : ∀ b ∈ B, b ≤ H-L+1) :
    Cover (A ∪ B) L (H+B.sum id) := by
  classical
  have hleft : ∀ b ∈ B.toList, b ∉ A := fun b hm ha =>
    Finset.disjoint_left.mp hfresh ha (Finset.mem_toList.mp hm)
  have hgap := coverGaps_of_bound (bs := B.toList) (fun b hm => hb b (Finset.mem_toList.mp hm))
  have hnew := h.extendList hLH B.toList B.nodup_toList hleft hgap
  simpa using hnew

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

abbrev GrowCover (n L : ℕ) : Prop :=
  Cover n.properDivisors L (n.properDivisors.sum id-L)

private theorem growWidth {D L S T : ℕ} (hD : 0<D) (hL : 1≤L) (hS : 2*L≤S) (hT : D*S≤T) :
    2*L ≤ T ∧ D*(S-2*L+1) ≤ T-2*L+1 := by
  have hsplit : S-2*L+1+(2*L-1)=S := by omega
  have hmul := congrArg (D*·) hsplit
  change D*(S-2*L+1+(2*L-1))=D*S at hmul
  rw [Nat.mul_add] at hmul
  have hlo := Nat.le_mul_of_pos_left (2*L-1) hD
  have hle := Nat.le_mul_of_pos_left S hD
  omega

theorem GrowSeed.raise {m p L k : ℕ} (seed : GrowSeed m p L) (hp : 0<p)
    (hk : 0<k) (hd : m ∣ k) (old : GrowCover k L) : GrowCover (p*k) L := by
  obtain ⟨D,hD⟩ := hd
  rw [Nat.mul_comm] at hD
  subst k
  have Dpos : 0<D := Nat.pos_of_mul_pos_right hk
  obtain ⟨Lpos,baseWidth,xs,nd,mem,gaps,room⟩ := seed
  let A := (D*m).properDivisors
  let F := (p*(D*m)).properDivisors
  let ys := xs.map (D*·)
  let C := A ∪ ys.toFinset
  have newWidth := growWidth Dpos Lpos baseWidth (scaledProperSum (m:=m) Dpos)
  change 2*L ≤ A.sum id ∧ D*(m.properDivisors.sum id-2*L+1) ≤ A.sum id-2*L+1 at newWidth
  have ysum : ys.sum = D*xs.sum := by
    simpa [ys] using List.sum_map_mul_left xs id D
  have ndy : ys.Nodup := nd.map (fun _ _ he => Nat.eq_of_mul_eq_mul_left Dpos he)
  have incoming (y) (hy : y∈ys) : y∈F ∧ y∉A := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hf,ha⟩ := mem x hx
    exact ⟨by simpa only [F,mul_left_comm D p m] using (scaledProperMem Dpos).mpr hf,
      fun hh => ha ((scaledProperMem Dpos).mp hh)⟩
  have keyGaps : coverGaps (A.sum id-L-L+1) ys = true :=
    coverGaps_scale gaps (by omega)
  have hLH : L ≤ A.sum id-L := by omega
  have first := old.extendList hLH ys ndy (fun x hx => (incoming x hx).2) keyGaps
  change Cover C L (A.sum id-L+ys.sum) at first
  have sub : C ⊆ F := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hy
    · have hx := Nat.mem_properDivisors.mp ha
      exact Nat.mem_properDivisors.mpr ⟨hx.1.trans (dvd_mul_left _ _),hx.2.trans_le (Nat.le_mul_of_pos_left _ hp)⟩
    · exact (incoming x (List.mem_toFinset.mp hy)).1
  have disj : Disjoint A ys.toFinset :=
    Finset.disjoint_left.mpr (fun x hx hy => (incoming x (List.mem_toFinset.mp hy)).2 hx)
  have sumC : C.sum id = A.sum id+ys.sum := by
    rw [show C=A∪ys.toFinset from rfl, Finset.sum_union disj]
    congr 1
    simpa using List.sum_toFinset id ndy
  let R := F\C
  have disRest : Disjoint C R := by
    exact Finset.disjoint_left.mpr (fun x hx h => (Finset.mem_sdiff.mp h).2 hx)
  have rangeNew : p*(D*m) ≤ 2*((A.sum id-L+ys.sum)-L+1) := by
    have rr := Nat.mul_le_mul_left D room
    rw [Nat.mul_left_comm D 2, Nat.mul_add D,← ysum] at rr
    rw [Nat.mul_left_comm D p] at rr
    omega
  have final := first.extendFinset (B:=R) (by omega) disRest (fun x hx => by
    have hproper : x∈F := (Finset.mem_sdiff.mp hx).1
    have bound := doubleLeOfProper hproper
    change 2*x≤p*(D*m) at bound
    omega)
  rw [show C∪R=F from Finset.union_sdiff_of_subset sub] at final
  have hsR : R.sum id+C.sum id=F.sum id := Finset.sum_sdiff sub
  change Cover F L (F.sum id-L)
  rw [←hsR,sumC]
  convert final using 1; omega

theorem GrowSeed.raiseMany {m p L k : ℕ} (seed : GrowSeed m p L) (hp : 0<p)
    (hk : 0<k) (hd : m ∣ k) (old : GrowCover k L) (e : ℕ) : GrowCover (p^e*k) L := by
  induction e with
  | zero => simpa using old
  | succ e ih =>
    rw [pow_succ',mul_assoc]
    exact seed.raise hp (Nat.mul_pos (pow_pos hp _) hk) (hd.trans (dvd_mul_left _ _)) ih

end OMA.WeirdSeven

open ArithmeticFunction
open OMA.WeirdSeven
namespace OMA.WeirdSix
private def seedBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let bits := seedBits ds
      bits ||| (bits <<< d)

private theorem seedBits_sound {ds : List ℕ} (hd : ds.Nodup) {z : ℕ}
    (hz : (seedBits ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hnd⟩
    simp only [seedBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with hold | ⟨hle, hnew⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hsum⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hsum]
      omega

private theorem seedCover_by_bits (ds : List ℕ) (L H : ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1) :
    Cover ds.toFinset L H := by
  intro z hL hH
  apply seedBits_sound hd
  have hv := congrArg (fun w : ℕ => w.testBit (z-L)) hb
  have hindex : z-L < H-L+1 := by omega
  simpa [hindex, show L + (z-L) = z by omega] using hv

theorem sixSeedCover (n L H : ℕ) (ds extra : List ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1)
    (hLH : L ≤ H) (hex : extra.Nodup)
    (hf : (extra.all fun a => decide (a ∉ ds)) = true)
    (hg : coverGaps (H-L+1) extra = true)
    (hdiv : ((ds ++ extra).all fun d => decide (n % d = 0 ∧ d < n)) = true) :
    Cover n.properDivisors L (H + extra.sum) := by
  apply ((seedCover_by_bits ds L H hd hb).extendList hLH extra hex
    (fun a ha hmem => (of_decide_eq_true <| List.all_eq_true.mp hf a ha) (List.mem_toFinset.mp hmem)) hg).mono
  intro d h
  have hh : d ∈ ds ++ extra := by simpa using h
  obtain ⟨hmod, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hh)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

private def seedGrowTest (p e : ℕ) (fs : List (ℕ × ℕ)) (L : ℕ) : Bool :=
  let m := p^e * factValue fs
  let S := geom p e * factSigma fs - m
  let xs := firstFourShellList p e fs
  factValid ((p,e)::fs) && decide (1 ≤ L ∧ 2*L ≤ S) &&
    coverGaps (S - 2*L + 1) xs && decide (p*m ≤ 2*(S - 2*L + 1 + xs.sum))

private theorem seedGrowTest_sound {p e L : ℕ} {fs : List (ℕ × ℕ)}
    (ht : seedGrowTest p e fs L = true) : GrowSeed (p^e * factValue fs) p L := by
  simp only [seedGrowTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hv,hlo⟩,hg⟩,hhi⟩ := ht
  have hsig := sigmaFact ((p,e)::fs) hv
  simp only [factValue, factSigma] at hsig
  have hsum : (p^e*factValue fs).properDivisors.sum id =
      geom p e * factSigma fs - p^e * factValue fs := by
    rw [← hsig, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hprime,hcop⟩,hf⟩ := hv
  have hnot := hprime.coprime_iff_not_dvd.mp hcop
  obtain ⟨hnd,hshell⟩ := firstFourShellList_spec p e hf
  unfold GrowSeed
  rw [hsum]
  refine ⟨hlo.1, hlo.2, firstFourShellList p e fs, hnd, ?_, hg, hhi⟩
  intro x hx
  have hxs : x ∈ raiseShell p e (factValue fs) := hshell ▸ List.mem_toFinset.mpr hx
  exact ⟨raiseShell_union hprime hnot ▸ Finset.mem_union_right _ hxs,
    fun hxold => Finset.disjoint_left.mp (raiseShell_disjoint hprime hnot) hxold hxs⟩


def raiseTests (a b c d r s L : ℕ) : Bool :=
  seedGrowTest 3 a [(7,b),(r,c),(s,d)] L &&
  seedGrowTest 7 b [(3,a),(r,c),(s,d)] L &&
  seedGrowTest r c [(3,a),(7,b),(s,d)] L &&
  seedGrowTest s d [(3,a),(7,b),(r,c)] L

theorem sixGrowFromBase (a b c d r s L i j h k : ℕ)
    (hr : 0 < r) (hs : 0 < s)
    (base : GrowCover (3^a*7^b*r^c*s^d) L)
    (cert : raiseTests a b c d r s L = true) :
    GrowCover (3^(a+i)*7^(b+j)*r^(c+h)*s^(d+k)) L := by
  let m := 3^a*7^b*r^c*s^d
  simp only [raiseTests, Bool.and_eq_true] at cert
  obtain ⟨⟨⟨t3,t7⟩,tr⟩,ts⟩ := cert
  have mp : 0 < m := by dsimp [m]; positivity
  have g3 : GrowSeed m 3 L := by
    simpa only [m, factValue, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound t3
  have g7 : GrowSeed m 7 L := by
    simpa only [m, factValue, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound t7
  have gr : GrowSeed m r L := by
    simpa only [m, factValue, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound tr
  have gs : GrowSeed m s L := by
    simpa only [m, factValue, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound ts
  have H3 := g3.raiseMany (by decide) mp dvd_rfl base i
  have M3 : m ∣ 3^i*m := dvd_mul_left _ _
  have H7 := g7.raiseMany (by decide) (Nat.mul_pos (by positivity) mp) M3 H3 j
  have M7 : m ∣ 7^j*(3^i*m) := M3.trans (dvd_mul_left _ _)
  have Hr := gr.raiseMany hr (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) mp)) M7 H7 h
  have Mr : m ∣ r^h*(7^j*(3^i*m)) := M7.trans (dvd_mul_left _ _)
  have Hs := gs.raiseMany hs (Nat.mul_pos (pow_pos hr _) (Nat.mul_pos (by positivity)
    (Nat.mul_pos (by positivity) mp))) Mr Hr k
  have val : s^k*(r^h*(7^j*(3^i*m)))=3^(a+i)*7^(b+j)*r^(c+h)*s^(d+k) := by
    simp only [m,pow_add]
    ring
  rwa [val] at Hs

theorem sixGrowFromBase_le {a b c d r s L i j h k : ℕ}
    (hr : 0 < r) (hs : 0 < s) (ha : a ≤ i) (hb : b ≤ j) (hc : c ≤ h) (hd : d ≤ k)
    (base : GrowCover (3^a*7^b*r^c*s^d) L)
    (cert : raiseTests a b c d r s L = true) :
    GrowCover (3^i*7^j*r^h*s^k) L := by
  simpa only [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb, Nat.add_sub_of_le hc,
    Nat.add_sub_of_le hd] using sixGrowFromBase a b c d r s L (i-a) (j-b) (h-c) (k-d) hr hs base cert

end OMA.WeirdSix

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve
namespace SeedKernel

private def seedBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let bits := seedBits ds
      bits ||| (bits <<< d)

private theorem seedBits_sound {ds : List ℕ} (hd : ds.Nodup) {z : ℕ}
    (hz : (seedBits ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hnd⟩
    simp only [seedBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with hold | ⟨hle, hnew⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hsum⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hsum]
      omega

private theorem seedCover_by_bits (ds : List ℕ) (L H : ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1) :
    Cover ds.toFinset L H := by
  intro z hL hH
  apply seedBits_sound hd
  have hv := congrArg (fun w : ℕ => w.testBit (z-L)) hb
  have hindex : z-L < H-L+1 := by omega
  simpa [hindex, show L + (z-L) = z by omega] using hv

private theorem baseCoverFromLists (n L H : ℕ) (ds extra : List ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1)
    (hLH : L ≤ H) (hex : extra.Nodup)
    (hf : (extra.all fun a => decide (a ∉ ds)) = true)
    (hg : coverGaps (H-L+1) extra = true)
    (hdiv : ((ds ++ extra).all fun d => decide (n % d = 0 ∧ d < n)) = true) :
    Cover n.properDivisors L (H + extra.sum) := by
  apply ((seedCover_by_bits ds L H hd hb).extendList hLH extra hex
    (fun a ha hmem => (of_decide_eq_true <| List.all_eq_true.mp hf a ha) (List.mem_toFinset.mp hmem)) hg).mono
  intro d h
  have hh : d ∈ ds ++ extra := by simpa using h
  obtain ⟨hmod, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hh)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

private def seedGrowTest (p e : ℕ) (fs : List (ℕ × ℕ)) (L : ℕ) : Bool :=
  let m := p^e * factValue fs
  let S := geom p e * factSigma fs - m
  let xs := firstFourShellList p e fs
  factValid ((p,e)::fs) && decide (1 ≤ L ∧ 2*L ≤ S) &&
    coverGaps (S - 2*L + 1) xs && decide (p*m ≤ 2*(S - 2*L + 1 + xs.sum))

private theorem seedGrowTest_sound {p e L : ℕ} {fs : List (ℕ × ℕ)}
    (ht : seedGrowTest p e fs L = true) : GrowSeed (p^e * factValue fs) p L := by
  simp only [seedGrowTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hv,hlo⟩,hg⟩,hhi⟩ := ht
  have hsig := sigmaFact ((p,e)::fs) hv
  simp only [factValue, factSigma] at hsig
  have hsum : (p^e*factValue fs).properDivisors.sum id =
      geom p e * factSigma fs - p^e * factValue fs := by
    rw [← hsig, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hprime,hcop⟩,hf⟩ := hv
  have hnot := hprime.coprime_iff_not_dvd.mp hcop
  obtain ⟨hnd,hshell⟩ := firstFourShellList_spec p e hf
  unfold GrowSeed
  rw [hsum]
  refine ⟨hlo.1, hlo.2, firstFourShellList p e fs, hnd, ?_, hg, hhi⟩
  intro x hx
  have hxs : x ∈ raiseShell p e (factValue fs) := hshell ▸ List.mem_toFinset.mpr hx
  exact ⟨raiseShell_union hprime hnot ▸ Finset.mem_union_right _ hxs,
    fun hxold => Finset.disjoint_left.mp (raiseShell_disjoint hprime hnot) hxold hxs⟩



structure Row where
  fs : List (ℕ × ℕ)
  L : ℕ
  cut : ℕ

def properList (fs : List (ℕ × ℕ)) : List ℕ :=
  ((firstFourDivList fs).filter (· < factValue fs)).insertionSort (· ≤ ·)

def baseOK (r : Row) : Bool :=
  let n := factValue r.fs
  let ds := (properList r.fs).take r.cut
  let rest := (properList r.fs).drop r.cut
  let H := ds.sum-r.L
  decide (factValid r.fs = true ∧ 0 < n ∧ r.L ≤ H ∧ ds.Nodup ∧ rest.Nodup) &&
    decide ((seedBits ds >>> r.L) % (2^(H-r.L+1)) = 2^(H-r.L+1)-1) &&
    (rest.all fun a => decide (a ∉ ds)) && coverGaps (H-r.L+1) rest &&
    ((ds++rest).all fun a => decide (n%a = 0 ∧ a<n)) &&
    decide (H+rest.sum = factSigma r.fs-n-r.L)

def rowOK (r : Row) : Bool := baseOK r && r.fs.all fun pe =>
  let others := r.fs.erase pe
  decide (factValue r.fs = pe.1^pe.2*factValue others) && seedGrowTest pe.1 pe.2 others r.L

private theorem checkedBase {r : Row} (ok : baseOK r = true) :
    0 < factValue r.fs ∧ GrowCover (factValue r.fs) r.L := by
  unfold baseOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨valid,hn,hLR,nd,restNd⟩,bits⟩,fresh⟩,gaps⟩,divs⟩,hs⟩ := ok
  have cover := baseCoverFromLists _ _ _ _ _ nd bits hLR restNd fresh gaps divs
  have sig := sigmaFact r.fs valid
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at sig
  refine ⟨hn,?_⟩
  unfold GrowCover
  rw [hs] at cover
  simpa only [← sig, Nat.add_sub_cancel, id_eq] using cover

private abbrev Aligned (fs gs : List (ℕ × ℕ)) :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) fs gs

private def extraValue : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ
  | (p,e)::xs, (_,f)::ys => p^(f-e) * extraValue xs ys
  | _, _ => 1

private theorem extra_spec {fs gs : List (ℕ × ℕ)} (h : Aligned fs gs) :
    extraValue fs gs * factValue fs = factValue gs := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hxy h ih =>
    obtain ⟨p,e⟩ := x
    obtain ⟨q,f⟩ := y
    obtain ⟨rfl,hle,_⟩ := hxy
    change p^(f-e) * extraValue xs ys * (p^e*factValue xs) = p^f*factValue ys
    rw [← ih, show f=e+(f-e) by omega, pow_add, Nat.add_sub_cancel_left]
    ac_rfl

private theorem growAligned {fs gs : List (ℕ × ℕ)} {m k L : ℕ} (h : Aligned fs gs)
    (seeds : ∀ x∈fs, GrowSeed m x.1 L) (hk : 0<k) (hd : m ∣ k) (base : GrowCover k L) :
    GrowCover (extraValue fs gs*k) L := by
  induction h generalizing k with
  | nil => simpa [extraValue] using base
  | @cons x y xs ys hxy h ih =>
    obtain ⟨p,e⟩ := x
    obtain ⟨q,f⟩ := y
    obtain ⟨rfl,hle,hp⟩ := hxy
    have raised := (seeds (p,e) (.head _)).raiseMany hp hk hd base (f-e)
    have result := ih (fun z hz => seeds z (.tail _ hz)) (Nat.mul_pos (pow_pos hp _) hk)
      (hd.trans (dvd_mul_left _ _)) raised
    simpa only [extraValue, mul_comm, mul_left_comm, mul_assoc] using result

def applyRow? (r : Row) (gs : List (ℕ × ℕ)) : Option ℕ :=
  if Aligned r.fs gs then some r.L else none

theorem applyRow_sound {r : Row} {gs L} (ok : rowOK r = true) (found : applyRow? r gs = some L) :
    GrowCover (factValue gs) L := by
  simp only [applyRow?] at found
  split at found
  next aligned =>
    obtain rfl := Option.some.inj found
    simp only [rowOK, Bool.and_eq_true] at ok
    obtain ⟨b,all⟩ := ok
    obtain ⟨hp,base⟩ := checkedBase b
    have seeds (x : ℕ × ℕ) (hx : x ∈ r.fs) : GrowSeed (factValue r.fs) x.1 r.L := by
      have h := List.all_eq_true.mp all x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      exact seedGrowTest_sound h.2
    exact extra_spec aligned ▸ growAligned aligned seeds hp dvd_rfl base
  next => simp at found

end SeedKernel
end OMA.WeirdTwelve

namespace OMA.WeirdTwelve.LookupBank
open SeedKernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows0 : List Row := [
  ⟨[(3,1),(5,1),(7,1),(11,1)],3,4⟩,
  ⟨[(3,1),(5,1),(7,1),(13,1)],3,5⟩,
  ⟨[(3,1),(5,1),(7,1),(17,1)],15,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(23,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(29,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(31,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1)],108,11⟩,
  ⟨[(3,1),(5,1),(7,1),(41,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(43,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(47,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1)],71,11⟩,
  ⟨[(3,1),(5,1),(7,1),(59,1)],74,11⟩,
  ⟨[(3,1),(5,1),(7,1),(61,1)],18,8⟩,
  ⟨[(3,1),(5,1),(7,1),(67,1)],18,8⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(73,1)],71,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(79,1)],74,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(83,1)],86,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(89,1)],89,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(97,1)],89,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(101,1)],89,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(103,1)],89,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(107,1)],89,11⟩,
  ⟨[(3,1),(5,1),(7,1),(71,1),(109,1)],89,11⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows1 : List Row := [
  ⟨[(3,1),(5,1),(7,1),(71,1),(113,1)],89,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(79,1)],71,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(83,1)],71,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(89,1)],71,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(97,1)],91,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(101,1)],91,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(103,1)],91,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(107,1)],91,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(109,1)],91,11⟩,
  ⟨[(3,1),(5,1),(7,1),(73,1),(113,1)],91,11⟩,
  ⟨[(3,1),(5,1),(7,1),(79,1),(83,1)],74,11⟩,
  ⟨[(3,1),(5,1),(7,1),(79,1),(89,1)],74,11⟩,
  ⟨[(3,1),(5,1),(7,1),(79,1),(97,1)],97,11⟩,
  ⟨[(3,1),(5,1),(7,1),(79,1),(101,1)],97,11⟩,
  ⟨[(3,1),(5,1),(7,1),(79,1),(103,1)],97,11⟩,
  ⟨[(3,1),(5,1),(7,1),(79,1),(107,1)],97,11⟩,
  ⟨[(3,1),(5,1),(7,1),(79,1),(109,1)],311,13⟩,
  ⟨[(3,1),(5,1),(7,1),(83,1),(89,1)],86,11⟩,
  ⟨[(3,1),(5,1),(7,1),(83,1),(97,1)],86,11⟩,
  ⟨[(3,1),(5,1),(7,1),(83,1),(101,1)],101,11⟩,
  ⟨[(3,1),(5,1),(7,1),(83,1),(103,1)],101,11⟩,
  ⟨[(3,1),(5,1),(7,1),(83,1),(107,1)],101,11⟩,
  ⟨[(3,1),(5,1),(7,1),(83,1),(109,1)],101,11⟩,
  ⟨[(3,1),(5,1),(7,1),(89,1),(97,1)],92,11⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows2 : List Row := [
  ⟨[(3,1),(5,1),(7,1),(89,1),(101,1)],104,11⟩,
  ⟨[(3,1),(5,1),(7,1),(89,1),(103,1)],92,11⟩,
  ⟨[(3,1),(5,1),(7,1),(89,1),(107,1)],104,11⟩,
  ⟨[(3,1),(5,1),(7,1),(89,1),(109,1)],104,11⟩,
  ⟨[(3,1),(5,1),(7,1),(97,1),(101,1)],377,14⟩,
  ⟨[(3,1),(5,1),(7,1),(97,1),(103,1)],294,13⟩,
  ⟨[(3,1),(5,1),(7,1),(97,1),(107,1)],309,13⟩,
  ⟨[(3,1),(5,1),(7,1),(97,1),(109,1)],309,13⟩,
  ⟨[(3,1),(5,1),(7,1),(101,1),(103,1)],606,15⟩,
  ⟨[(3,1),(5,1),(7,1),(101,1),(107,1)],407,13⟩,
  ⟨[(3,1),(5,1),(7,1),(101,1),(109,1)],401,13⟩,
  ⟨[(3,1),(5,1),(7,1),(103,1),(107,1)],412,14⟩,
  ⟨[(3,1),(5,1),(7,1),(103,1),(109,1)],312,13⟩,
  ⟨[(3,1),(5,1),(7,1),(107,1),(109,1)],961,16⟩,
  ⟨[(3,1),(5,1),(11,1),(13,1)],11,7⟩,
  ⟨[(3,1),(5,1),(11,1),(17,1)],14,7⟩,
  ⟨[(3,1),(5,1),(11,1),(19,1)],14,7⟩,
  ⟨[(3,1),(5,1),(11,1),(23,1)],26,8⟩,
  ⟨[(3,1),(5,1),(11,1),(29,1)],29,8⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1)],78,10⟩,
  ⟨[(3,1),(5,1),(11,1),(37,1)],84,10⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1)],152,12⟩,
  ⟨[(3,1),(5,1),(11,1),(43,1)],127,12⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(53,1)],47,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows3 : List Row := [
  ⟨[(3,1),(5,1),(11,1),(47,1),(59,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(61,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(67,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(71,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(73,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(79,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(83,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(89,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(97,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(101,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(47,1),(103,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(59,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(61,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(67,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(71,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(73,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(79,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(83,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(89,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(97,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(53,1),(101,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(61,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(67,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(71,1)],47,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows4 : List Row := [
  ⟨[(3,1),(5,1),(11,1),(59,1),(73,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(79,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(83,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(89,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(97,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(59,1),(101,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(61,1),(67,1)],212,12⟩,
  ⟨[(3,1),(5,1),(11,1),(61,1),(71,1)],47,10⟩,
  ⟨[(3,1),(5,1),(11,1),(61,1),(73,1)],212,12⟩,
  ⟨[(3,1),(5,1),(11,1),(61,1),(79,1)],163,11⟩,
  ⟨[(3,1),(5,1),(11,1),(61,1),(83,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(61,1),(89,1)],191,12⟩,
  ⟨[(3,1),(5,1),(11,1),(61,1),(97,1)],84,10⟩,
  ⟨[(3,1),(5,1),(11,1),(67,1),(71,1)],47,9⟩,
  ⟨[(3,1),(5,1),(11,1),(67,1),(73,1)],151,11⟩,
  ⟨[(3,1),(5,1),(11,1),(67,1),(79,1)],78,10⟩,
  ⟨[(3,1),(5,1),(11,1),(67,1),(83,1)],194,11⟩,
  ⟨[(3,1),(5,1),(11,1),(67,1),(89,1)],81,10⟩,
  ⟨[(3,1),(5,1),(11,1),(67,1),(97,1)],111,10⟩,
  ⟨[(3,1),(5,1),(11,1),(71,1),(73,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(71,1),(79,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(71,1),(83,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(71,1),(89,1)],47,8⟩,
  ⟨[(3,1),(5,1),(11,1),(71,1),(97,1)],47,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows5 : List Row := [
  ⟨[(3,1),(5,1),(11,1),(73,1),(79,1)],102,10⟩,
  ⟨[(3,1),(5,1),(11,1),(73,1),(83,1)],81,10⟩,
  ⟨[(3,1),(5,1),(11,1),(73,1),(89,1)],206,12⟩,
  ⟨[(3,1),(5,1),(11,1),(79,1),(83,1)],209,11⟩,
  ⟨[(3,1),(5,1),(11,1),(79,1),(89,1)],78,10⟩,
  ⟨[(3,1),(5,1),(11,1),(83,1),(89,1)],130,11⟩,
  ⟨[(3,1),(5,1),(13,1),(17,1)],28,8⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(23,1)],65,10⟩,
  ⟨[(3,1),(5,1),(13,1),(29,1)],65,10⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1)],135,12⟩,
  ⟨[(3,1),(5,1),(13,1),(37,1)],65,10⟩,
  ⟨[(3,1),(5,1),(13,1),(41,1)],93,12⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(47,1)],42,8⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(53,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(59,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(61,1)],51,8⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(67,1)],160,12⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(71,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(73,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(79,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(43,1),(83,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(47,1),(53,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(47,1),(59,1)],50,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows6 : List Row := [
  ⟨[(3,1),(5,1),(13,1),(47,1),(61,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(47,1),(67,1)],78,10⟩,
  ⟨[(3,1),(5,1),(13,1),(47,1),(71,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(47,1),(73,1)],112,11⟩,
  ⟨[(3,1),(5,1),(13,1),(47,1),(79,1)],191,12⟩,
  ⟨[(3,1),(5,1),(13,1),(47,1),(83,1)],78,10⟩,
  ⟨[(3,1),(5,1),(13,1),(53,1),(59,1)],52,10⟩,
  ⟨[(3,1),(5,1),(13,1),(53,1),(61,1)],92,12⟩,
  ⟨[(3,1),(5,1),(13,1),(53,1),(67,1)],198,11⟩,
  ⟨[(3,1),(5,1),(13,1),(53,1),(71,1)],65,10⟩,
  ⟨[(3,1),(5,1),(13,1),(53,1),(73,1)],104,10⟩,
  ⟨[(3,1),(5,1),(13,1),(53,1),(79,1)],144,11⟩,
  ⟨[(3,1),(5,1),(13,1),(59,1),(61,1)],52,11⟩,
  ⟨[(3,1),(5,1),(13,1),(59,1),(67,1)],52,11⟩,
  ⟨[(3,1),(5,1),(13,1),(59,1),(71,1)],52,10⟩,
  ⟨[(3,1),(5,1),(13,1),(59,1),(73,1)],174,11⟩,
  ⟨[(3,1),(5,1),(13,1),(61,1),(67,1)],52,11⟩,
  ⟨[(3,1),(5,1),(13,1),(61,1),(71,1)],52,11⟩,
  ⟨[(3,1),(5,1),(13,1),(61,1),(73,1)],165,11⟩,
  ⟨[(3,1),(5,1),(13,1),(67,1),(71,1)],65,11⟩,
  ⟨[(3,1),(5,1),(13,1),(67,1),(73,1)],65,11⟩,
  ⟨[(3,1),(5,1),(13,1),(71,1),(73,1)],65,12⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(23,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(29,1)],32,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows7 : List Row := [
  ⟨[(3,1),(5,1),(17,1),(19,1),(31,1)],31,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(37,1)],51,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(41,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(43,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(47,1)],50,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(53,1)],65,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(59,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(61,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(67,1)],65,11⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(71,1)],65,10⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(73,1)],65,10⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(79,1)],65,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(83,1)],65,9⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(89,1)],65,11⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(97,1)],65,10⟩,
  ⟨[(3,1),(5,1),(17,1),(19,1),(101,1)],65,10⟩,
  ⟨[(3,1),(5,1),(17,1),(23,1)],82,11⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(31,1)],59,9⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(37,1)],80,10⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(41,1)],44,9⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(43,1)],83,10⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(47,1)],79,9⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(53,1)],64,9⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(59,1)],59,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows8 : List Row := [
  ⟨[(3,1),(5,1),(17,1),(29,1),(61,1)],64,10⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(67,1)],80,9⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(71,1)],83,9⟩,
  ⟨[(3,1),(5,1),(17,1),(29,1),(73,1)],64,9⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(37,1)],96,10⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(41,1)],44,9⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(43,1)],46,9⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(47,1)],62,10⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(53,1)],96,10⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(59,1)],62,9⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(61,1)],59,9⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(67,1)],96,10⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(71,1)],82,10⟩,
  ⟨[(3,1),(5,1),(17,1),(31,1),(73,1)],81,9⟩,
  ⟨[(3,1),(5,1),(17,1),(37,1),(41,1)],81,10⟩,
  ⟨[(3,1),(5,1),(17,1),(37,1),(43,1)],83,10⟩,
  ⟨[(3,1),(5,1),(17,1),(37,1),(47,1)],96,10⟩,
  ⟨[(3,1),(5,1),(17,1),(37,1),(53,1)],83,10⟩,
  ⟨[(3,1),(5,1),(17,1),(37,1),(59,1)],99,10⟩,
  ⟨[(3,1),(5,1),(17,1),(37,1),(61,1)],96,10⟩,
  ⟨[(3,1),(5,1),(17,1),(37,1),(67,1)],99,10⟩,
  ⟨[(3,1),(5,1),(17,1),(41,1),(43,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(41,1),(47,1)],44,9⟩,
  ⟨[(3,1),(5,1),(17,1),(41,1),(53,1)],81,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows9 : List Row := [
  ⟨[(3,1),(5,1),(17,1),(41,1),(59,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(41,1),(61,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(41,1),(67,1)],81,9⟩,
  ⟨[(3,1),(5,1),(17,1),(43,1),(47,1)],46,8⟩,
  ⟨[(3,1),(5,1),(17,1),(43,1),(53,1)],83,10⟩,
  ⟨[(3,1),(5,1),(17,1),(43,1),(59,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(43,1),(61,1)],54,9⟩,
  ⟨[(3,1),(5,1),(17,1),(43,1),(67,1)],97,10⟩,
  ⟨[(3,1),(5,1),(17,1),(47,1),(53,1)],98,11⟩,
  ⟨[(3,1),(5,1),(17,1),(47,1),(59,1)],62,9⟩,
  ⟨[(3,1),(5,1),(17,1),(47,1),(61,1)],191,12⟩,
  ⟨[(3,1),(5,1),(17,1),(53,1),(59,1)],99,10⟩,
  ⟨[(3,1),(5,1),(17,1),(53,1),(61,1)],96,10⟩,
  ⟨[(3,1),(5,1),(17,1),(59,1),(61,1)],59,9⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(29,1)],60,9⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(31,1)],68,10⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(37,1)],68,11⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(41,1)],72,10⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(43,1)],57,9⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(47,1)],65,9⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(53,1)],68,10⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(59,1)],72,9⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(61,1)],129,11⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(67,1)],65,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows10 : List Row := [
  ⟨[(3,1),(5,1),(19,1),(23,1),(71,1)],126,11⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(73,1)],129,13⟩,
  ⟨[(3,1),(5,1),(19,1),(23,1),(79,1)],129,12⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(31,1)],42,9⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(37,1)],84,10⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(41,1)],56,9⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(43,1)],75,10⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(47,1)],84,9⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(53,1)],71,9⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(59,1)],71,10⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(61,1)],75,9⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(67,1)],75,10⟩,
  ⟨[(3,1),(5,1),(19,1),(29,1),(71,1)],84,9⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(37,1)],68,9⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(41,1)],106,10⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(43,1)],88,10⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(47,1)],65,10⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(53,1)],87,9⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(59,1)],49,8⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(61,1)],106,10⟩,
  ⟨[(3,1),(5,1),(19,1),(31,1),(67,1)],65,10⟩,
  ⟨[(3,1),(5,1),(19,1),(37,1),(41,1)],109,11⟩,
  ⟨[(3,1),(5,1),(19,1),(37,1),(43,1)],94,10⟩,
  ⟨[(3,1),(5,1),(19,1),(37,1),(47,1)],84,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows11 : List Row := [
  ⟨[(3,1),(5,1),(19,1),(37,1),(53,1)],144,11⟩,
  ⟨[(3,1),(5,1),(19,1),(37,1),(59,1)],166,11⟩,
  ⟨[(3,1),(5,1),(19,1),(37,1),(61,1)],145,11⟩,
  ⟨[(3,1),(5,1),(19,1),(41,1),(43,1)],75,10⟩,
  ⟨[(3,1),(5,1),(19,1),(41,1),(47,1)],55,9⟩,
  ⟨[(3,1),(5,1),(19,1),(41,1),(53,1)],109,10⟩,
  ⟨[(3,1),(5,1),(19,1),(41,1),(59,1)],150,11⟩,
  ⟨[(3,1),(5,1),(19,1),(41,1),(61,1)],150,11⟩,
  ⟨[(3,1),(5,1),(19,1),(43,1),(47,1)],137,11⟩,
  ⟨[(3,1),(5,1),(19,1),(43,1),(53,1)],108,11⟩,
  ⟨[(3,1),(5,1),(19,1),(43,1),(59,1)],113,11⟩,
  ⟨[(3,1),(5,1),(19,1),(43,1),(61,1)],103,10⟩,
  ⟨[(3,1),(5,1),(19,1),(47,1),(53,1)],137,10⟩,
  ⟨[(3,1),(5,1),(19,1),(47,1),(59,1)],89,10⟩,
  ⟨[(3,1),(5,1),(19,1),(53,1),(59,1)],143,12⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(31,1)],83,10⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(37,1)],124,10⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(41,1)],82,10⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(43,1)],110,10⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(47,1)],110,10⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(53,1)],67,9⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(59,1)],82,10⟩,
  ⟨[(3,1),(5,1),(23,1),(29,1),(61,1)],87,10⟩,
  ⟨[(3,1),(5,1),(23,1),(31,1),(37,1)],83,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows12 : List Row := [
  ⟨[(3,1),(5,1),(23,1),(31,1),(41,1)],87,10⟩,
  ⟨[(3,1),(5,1),(23,1),(31,1),(43,1)],92,10⟩,
  ⟨[(3,1),(5,1),(23,1),(31,1),(47,1)],81,9⟩,
  ⟨[(3,1),(5,1),(23,1),(31,1),(53,1)],87,9⟩,
  ⟨[(3,1),(5,1),(23,1),(31,1),(59,1)],82,9⟩,
  ⟨[(3,1),(5,1),(23,1),(31,1),(61,1)],92,9⟩,
  ⟨[(3,1),(5,1),(23,1),(37,1),(41,1)],104,10⟩,
  ⟨[(3,1),(5,1),(23,1),(37,1),(43,1)],106,10⟩,
  ⟨[(3,1),(5,1),(23,1),(37,1),(47,1)],83,10⟩,
  ⟨[(3,1),(5,1),(23,1),(37,1),(53,1)],105,10⟩,
  ⟨[(3,1),(5,1),(23,1),(37,1),(59,1)],95,10⟩,
  ⟨[(3,1),(5,1),(23,1),(41,1),(43,1)],146,10⟩,
  ⟨[(3,1),(5,1),(23,1),(41,1),(47,1)],106,10⟩,
  ⟨[(3,1),(5,1),(23,1),(41,1),(53,1)],107,10⟩,
  ⟨[(3,1),(5,1),(23,1),(43,1),(47,1)],127,11⟩,
  ⟨[(3,1),(5,1),(23,1),(43,1),(53,1)],110,10⟩,
  ⟨[(3,1),(5,1),(23,1),(47,1),(53,1)],153,10⟩,
  ⟨[(3,1),(5,1),(29,1),(31,1),(37,1)],105,10⟩,
  ⟨[(3,1),(5,1),(29,1),(31,1),(41,1)],116,11⟩,
  ⟨[(3,1),(5,1),(29,1),(31,1),(43,1)],116,10⟩,
  ⟨[(3,1),(5,1),(29,1),(31,1),(47,1)],105,10⟩,
  ⟨[(3,1),(5,1),(29,1),(31,1),(53,1)],116,10⟩,
  ⟨[(3,1),(5,1),(29,1),(37,1),(41,1)],119,11⟩,
  ⟨[(3,1),(5,1),(29,1),(37,1),(43,1)],124,11⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows13 : List Row := [
  ⟨[(3,1),(5,1),(29,1),(37,1),(47,1)],124,10⟩,
  ⟨[(3,1),(5,1),(29,1),(37,1),(53,1),(59,1)],52,8⟩,
  ⟨[(3,1),(5,1),(29,1),(41,1),(43,1)],116,11⟩,
  ⟨[(3,1),(5,1),(29,1),(41,1),(47,1),(53,1)],44,8⟩,
  ⟨[(3,1),(5,1),(29,1),(41,1),(47,1),(59,1)],114,10⟩,
  ⟨[(3,1),(5,1),(29,1),(43,1),(47,1),(53,1)],90,10⟩,
  ⟨[(3,1),(5,1),(31,1),(37,1),(41,1)],123,11⟩,
  ⟨[(3,1),(5,1),(31,1),(37,1),(43,1)],124,11⟩,
  ⟨[(3,1),(5,1),(31,1),(37,1),(47,1),(53,1)],81,9⟩,
  ⟨[(3,1),(5,1),(31,1),(37,1),(47,1),(59,1)],45,8⟩,
  ⟨[(3,1),(5,1),(31,1),(41,1),(43,1),(47,1)],70,9⟩,
  ⟨[(3,1),(5,1),(31,1),(41,1),(43,1),(53,1)],123,10⟩,
  ⟨[(3,1),(5,1),(31,1),(41,1),(43,1),(59,1)],87,10⟩,
  ⟨[(3,1),(5,1),(31,1),(41,1),(47,1),(53,1)],44,8⟩,
  ⟨[(3,1),(5,1),(31,1),(43,1),(47,1),(53,1)],61,10⟩,
  ⟨[(3,1),(5,1),(37,1),(41,1),(43,1),(47,1)],119,10⟩,
  ⟨[(3,1),(5,1),(37,1),(41,1),(43,1),(53,1)],76,10⟩,
  ⟨[(3,1),(7,1),(11,1),(13,1)],31,9⟩,
  ⟨[(3,1),(7,1),(11,1),(17,1)],68,10⟩,
  ⟨[(3,1),(7,1),(11,1),(19,1)],50,10⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1)],248,15⟩,
  ⟨[(3,1),(7,1),(11,1),(29,1),(31,1)],28,7⟩,
  ⟨[(3,1),(7,1),(11,1),(29,1),(37,1)],47,9⟩,
  ⟨[(3,1),(7,1),(11,1),(29,1),(41,1)],101,11⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows14 : List Row := [
  ⟨[(3,1),(7,1),(11,1),(29,1),(43,1)],60,9⟩,
  ⟨[(3,1),(7,1),(11,1),(29,1),(47,1)],104,11⟩,
  ⟨[(3,1),(7,1),(11,1),(31,1)],248,15⟩,
  ⟨[(3,1),(7,1),(11,1),(37,1)],252,15⟩,
  ⟨[(3,1),(7,1),(11,1),(41,1),(43,1)],39,8⟩,
  ⟨[(3,1),(7,1),(13,1),(17,1)],37,9⟩,
  ⟨[(3,1),(7,1),(13,1),(19,1)],19,7⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1)],250,15⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1)],206,15⟩,
  ⟨[(3,1),(7,1),(13,1),(31,1),(37,1)],37,9⟩,
  ⟨[(3,1),(7,1),(13,1),(31,1),(41,1)],37,9⟩,
  ⟨[(3,1),(7,1),(13,1),(31,1),(43,1)],80,10⟩,
  ⟨[(3,1),(7,1),(13,1),(37,1),(41,1)],37,9⟩,
  ⟨[(3,1),(7,1),(17,1),(19,1),(23,1)],57,9⟩,
  ⟨[(3,1),(7,1),(17,1),(19,1),(29,1)],64,10⟩,
  ⟨[(3,1),(7,1),(17,1),(19,1),(31,1)],67,10⟩,
  ⟨[(3,1),(7,1),(17,1),(19,1),(37,1)],54,10⟩,
  ⟨[(3,1),(7,1),(17,1),(19,1),(41,1)],57,10⟩,
  ⟨[(3,1),(7,1),(17,1),(19,1),(43,1)],57,10⟩,
  ⟨[(3,1),(7,1),(17,1),(23,1),(29,1)],67,9⟩,
  ⟨[(3,1),(7,1),(17,1),(23,1),(31,1)],89,10⟩,
  ⟨[(3,1),(7,1),(17,1),(23,1),(37,1)],126,11⟩,
  ⟨[(3,1),(7,1),(17,1),(23,1),(41,1)],177,13⟩,
  ⟨[(3,1),(7,1),(17,1),(29,1),(31,1)],67,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows15 : List Row := [
  ⟨[(3,1),(7,1),(17,1),(29,1),(37,1)],104,10⟩,
  ⟨[(3,1),(7,1),(17,1),(31,1),(37,1)],88,10⟩,
  ⟨[(3,1),(7,1),(19,1),(23,1),(29,1)],39,8⟩,
  ⟨[(3,1),(7,1),(19,1),(23,1),(31,1)],38,9⟩,
  ⟨[(3,1),(7,1),(19,1),(23,1),(37,1)],76,10⟩,
  ⟨[(3,1),(7,1),(19,1),(29,1),(31,1)],103,10⟩,
  ⟨[(3,1),(7,1),(19,1),(29,1),(37,1)],104,11⟩,
  ⟨[(3,1),(7,1),(19,1),(31,1),(37,1)],107,10⟩,
  ⟨[(3,1),(7,1),(23,1),(29,1),(31,1)],67,9⟩,
  ⟨[(3,1),(11,1),(13,1),(17,1),(19,1)],39,8⟩,
  ⟨[(3,1),(11,1),(13,1),(17,1),(23,1)],23,7⟩,
  ⟨[(3,1),(11,1),(13,1),(17,1),(29,1)],39,8⟩,
  ⟨[(3,1),(11,1),(13,1),(17,1),(31,1)],39,8⟩,
  ⟨[(3,1),(11,1),(13,1),(19,1),(23,1)],42,8⟩,
  ⟨[(3,1),(11,1),(13,1),(19,1),(29,1)],39,8⟩,
  ⟨[(3,1),(11,1),(13,1),(19,1),(31,1)],42,8⟩,
  ⟨[(3,1),(11,1),(13,1),(23,1),(29,1)],32,7⟩,
  ⟨[(3,1),(11,1),(17,1),(19,1),(23,1)],50,11⟩,
  ⟨[(3,1),(11,1),(17,1),(19,1),(29,1)],43,9⟩,
  ⟨[(3,1),(13,1),(17,1),(19,1),(23,1)],49,11⟩,
  ⟨[(3,2),(5,1),(11,1),(19,1)],8,7⟩,
  ⟨[(3,2),(5,1),(11,1),(23,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(29,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(31,1)],23,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows16 : List Row := [
  ⟨[(3,2),(5,1),(11,1),(37,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(41,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(43,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(47,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(53,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(59,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(61,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(67,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(71,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(73,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(79,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(83,1)],23,8⟩,
  ⟨[(3,2),(5,1),(11,1),(89,1)],23,8⟩,
  ⟨[(3,2),(5,1),(13,1),(17,1)],12,6⟩,
  ⟨[(3,2),(5,1),(13,1),(19,1)],12,6⟩,
  ⟨[(3,2),(5,1),(13,1),(23,1)],12,6⟩,
  ⟨[(3,2),(5,1),(13,1),(29,1)],12,7⟩,
  ⟨[(3,2),(5,1),(13,1),(31,1)],12,7⟩,
  ⟨[(3,2),(5,1),(13,1),(37,1)],36,8⟩,
  ⟨[(3,2),(5,1),(13,1),(41,1)],36,8⟩,
  ⟨[(3,2),(5,1),(13,1),(43,1)],36,9⟩,
  ⟨[(3,2),(5,1),(13,1),(47,1)],36,8⟩,
  ⟨[(3,2),(5,1),(13,1),(53,1)],36,8⟩,
  ⟨[(3,2),(5,1),(13,1),(59,1)],36,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows17 : List Row := [
  ⟨[(3,2),(5,1),(13,1),(61,1)],36,9⟩,
  ⟨[(3,2),(5,1),(13,1),(67,1)],36,9⟩,
  ⟨[(3,2),(5,1),(13,1),(71,1)],36,9⟩,
  ⟨[(3,2),(5,1),(13,1),(73,1)],36,9⟩,
  ⟨[(3,2),(5,1),(13,1),(79,1)],36,9⟩,
  ⟨[(3,2),(5,1),(13,1),(83,1)],36,9⟩,
  ⟨[(3,2),(5,1),(17,1),(19,1)],12,6⟩,
  ⟨[(3,2),(5,1),(17,1),(23,1)],12,6⟩,
  ⟨[(3,2),(5,1),(17,1),(29,1)],12,7⟩,
  ⟨[(3,2),(5,1),(17,1),(31,1)],12,7⟩,
  ⟨[(3,2),(5,1),(17,1),(37,1)],40,8⟩,
  ⟨[(3,2),(5,1),(17,1),(41,1)],44,9⟩,
  ⟨[(3,2),(5,1),(17,1),(43,1)],40,8⟩,
  ⟨[(3,2),(5,1),(17,1),(47,1)],44,8⟩,
  ⟨[(3,2),(5,1),(17,1),(53,1)],44,8⟩,
  ⟨[(3,2),(5,1),(17,1),(59,1)],44,8⟩,
  ⟨[(3,2),(5,1),(17,1),(61,1)],44,9⟩,
  ⟨[(3,2),(5,1),(17,1),(67,1)],44,9⟩,
  ⟨[(3,2),(5,1),(17,1),(71,1)],44,9⟩,
  ⟨[(3,2),(5,1),(17,1),(73,1)],44,9⟩,
  ⟨[(3,2),(5,1),(17,1),(79,1)],44,9⟩,
  ⟨[(3,2),(5,1),(17,1),(83,1)],44,9⟩,
  ⟨[(3,2),(5,1),(19,1),(23,1)],12,7⟩,
  ⟨[(3,2),(5,1),(19,1),(29,1)],27,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows18 : List Row := [
  ⟨[(3,2),(5,1),(19,1),(31,1)],27,8⟩,
  ⟨[(3,2),(5,1),(19,1),(37,1)],27,8⟩,
  ⟨[(3,2),(5,1),(19,1),(41,1)],27,8⟩,
  ⟨[(3,2),(5,1),(19,1),(43,1)],42,8⟩,
  ⟨[(3,2),(5,1),(19,1),(47,1)],42,8⟩,
  ⟨[(3,2),(5,1),(19,1),(53,1)],42,8⟩,
  ⟨[(3,2),(5,1),(19,1),(59,1)],57,9⟩,
  ⟨[(3,2),(5,1),(19,1),(61,1)],57,9⟩,
  ⟨[(3,2),(5,1),(19,1),(67,1)],57,9⟩,
  ⟨[(3,2),(5,1),(19,1),(71,1)],57,9⟩,
  ⟨[(3,2),(5,1),(19,1),(73,1)],57,9⟩,
  ⟨[(3,2),(5,1),(19,1),(79,1)],57,9⟩,
  ⟨[(3,2),(5,1),(23,1),(29,1)],23,8⟩,
  ⟨[(3,2),(5,1),(23,1),(31,1)],23,8⟩,
  ⟨[(3,2),(5,1),(23,1),(37,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(41,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(43,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(47,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(53,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(59,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(61,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(67,1)],35,8⟩,
  ⟨[(3,2),(5,1),(23,1),(71,1)],68,10⟩,
  ⟨[(3,2),(5,1),(23,1),(73,1)],68,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows19 : List Row := [
  ⟨[(3,2),(5,1),(23,1),(79,1)],183,12⟩,
  ⟨[(3,2),(5,1),(29,1),(31,1)],72,10⟩,
  ⟨[(3,2),(5,1),(29,1),(37,1)],119,11⟩,
  ⟨[(3,2),(5,1),(29,1),(41,1)],82,11⟩,
  ⟨[(3,2),(5,1),(29,1),(43,1)],41,9⟩,
  ⟨[(3,2),(5,1),(29,1),(47,1)],124,11⟩,
  ⟨[(3,2),(5,1),(29,1),(53,1)],41,9⟩,
  ⟨[(3,2),(5,1),(29,1),(59,1)],86,10⟩,
  ⟨[(3,2),(5,1),(29,1),(61,1)],41,8⟩,
  ⟨[(3,2),(5,1),(29,1),(67,1)],41,8⟩,
  ⟨[(3,2),(5,1),(29,1),(71,1)],68,10⟩,
  ⟨[(3,2),(5,1),(29,1),(73,1)],114,11⟩,
  ⟨[(3,2),(5,1),(31,1),(37,1)],27,7⟩,
  ⟨[(3,2),(5,1),(31,1),(41,1)],84,10⟩,
  ⟨[(3,2),(5,1),(31,1),(43,1)],43,9⟩,
  ⟨[(3,2),(5,1),(31,1),(47,1)],43,9⟩,
  ⟨[(3,2),(5,1),(31,1),(53,1)],43,9⟩,
  ⟨[(3,2),(5,1),(31,1),(59,1)],43,9⟩,
  ⟨[(3,2),(5,1),(31,1),(61,1)],88,10⟩,
  ⟨[(3,2),(5,1),(31,1),(67,1)],43,9⟩,
  ⟨[(3,2),(5,1),(31,1),(71,1)],68,10⟩,
  ⟨[(3,2),(5,1),(31,1),(73,1)],116,11⟩,
  ⟨[(3,2),(5,1),(37,1),(41,1)],146,11⟩,
  ⟨[(3,2),(5,1),(37,1),(43,1)],123,11⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows20 : List Row := [
  ⟨[(3,2),(5,1),(37,1),(47,1)],119,11⟩,
  ⟨[(3,2),(5,1),(37,1),(53,1)],147,11⟩,
  ⟨[(3,2),(5,1),(37,1),(59,1)],94,10⟩,
  ⟨[(3,2),(5,1),(37,1),(61,1)],151,11⟩,
  ⟨[(3,2),(5,1),(37,1),(67,1)],148,11⟩,
  ⟨[(3,2),(5,1),(37,1),(71,1)],156,11⟩,
  ⟨[(3,2),(5,1),(37,1),(73,1)],109,11⟩,
  ⟨[(3,2),(5,1),(41,1),(43,1)],164,11⟩,
  ⟨[(3,2),(5,1),(41,1),(47,1)],131,11⟩,
  ⟨[(3,2),(5,1),(41,1),(53,1)],244,12⟩,
  ⟨[(3,2),(5,1),(41,1),(59,1)],217,12⟩,
  ⟨[(3,2),(5,1),(41,1),(61,1)],159,11⟩,
  ⟨[(3,2),(5,1),(41,1),(67,1)],176,11⟩,
  ⟨[(3,2),(5,1),(41,1),(71,1)],160,11⟩,
  ⟨[(3,2),(5,1),(41,1),(73,1)],208,12⟩,
  ⟨[(3,2),(5,1),(43,1),(47,1)],132,11⟩,
  ⟨[(3,2),(5,1),(43,1),(53,1)],141,11⟩,
  ⟨[(3,2),(5,1),(43,1),(59,1)],215,12⟩,
  ⟨[(3,2),(5,1),(43,1),(61,1)],172,11⟩,
  ⟨[(3,2),(5,1),(43,1),(67,1)],167,11⟩,
  ⟨[(3,2),(5,1),(43,1),(71,1)],212,12⟩,
  ⟨[(3,2),(5,1),(43,1),(73,1)],330,12⟩,
  ⟨[(3,2),(5,1),(47,1),(53,1)],186,12⟩,
  ⟨[(3,2),(5,1),(47,1),(59,1)],149,11⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows21 : List Row := [
  ⟨[(3,2),(5,1),(47,1),(61,1)],225,12⟩,
  ⟨[(3,2),(5,1),(47,1),(67,1)],186,11⟩,
  ⟨[(3,2),(5,1),(47,1),(71,1)],186,11⟩,
  ⟨[(3,2),(5,1),(53,1),(59,1)],212,11⟩,
  ⟨[(3,2),(5,1),(53,1),(61,1)],195,11⟩,
  ⟨[(3,2),(5,1),(53,1),(67,1)],249,12⟩,
  ⟨[(3,2),(5,1),(53,1),(71,1)],257,12⟩,
  ⟨[(3,2),(5,1),(59,1),(61,1)],520,13⟩,
  ⟨[(3,2),(5,1),(59,1),(67,1)],213,11⟩,
  ⟨[(3,2),(5,1),(59,1),(71,1)],225,11⟩,
  ⟨[(3,2),(5,1),(61,1),(67,1)],486,13⟩,
  ⟨[(3,2),(5,1),(61,1),(71,1)],240,11⟩,
  ⟨[(3,2),(5,1),(67,1),(71,1)],392,13⟩,
  ⟨[(3,2),(7,1),(11,1),(13,1)],7,5⟩,
  ⟨[(3,2),(7,1),(11,1),(17,1)],7,5⟩,
  ⟨[(3,2),(7,1),(11,1),(19,1)],7,7⟩,
  ⟨[(3,2),(7,1),(11,1),(23,1)],7,7⟩,
  ⟨[(3,2),(7,1),(11,1),(29,1)],27,9⟩,
  ⟨[(3,2),(7,1),(11,1),(31,1)],27,8⟩,
  ⟨[(3,2),(7,1),(11,1),(37,1)],27,8⟩,
  ⟨[(3,2),(7,1),(11,1),(41,1)],27,8⟩,
  ⟨[(3,2),(7,1),(11,1),(43,1)],27,8⟩,
  ⟨[(3,2),(7,1),(11,1),(47,1)],27,8⟩,
  ⟨[(3,2),(7,1),(11,1),(53,1)],60,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows22 : List Row := [
  ⟨[(3,2),(7,1),(11,1),(59,1)],27,8⟩,
  ⟨[(3,2),(7,1),(11,1),(61,1)],60,9⟩,
  ⟨[(3,2),(7,1),(11,1),(67,1)],60,9⟩,
  ⟨[(3,2),(7,1),(11,1),(71,1)],60,9⟩,
  ⟨[(3,2),(7,1),(11,1),(73,1)],60,9⟩,
  ⟨[(3,2),(7,1),(11,1),(79,1)],60,9⟩,
  ⟨[(3,2),(7,1),(11,1),(83,1)],60,9⟩,
  ⟨[(3,2),(7,1),(13,1),(17,1)],16,7⟩,
  ⟨[(3,2),(7,1),(13,1),(23,1)],19,7⟩,
  ⟨[(3,2),(7,1),(13,1),(29,1)],28,8⟩,
  ⟨[(3,2),(7,1),(13,1),(31,1)],37,9⟩,
  ⟨[(3,2),(7,1),(13,1),(37,1)],37,9⟩,
  ⟨[(3,2),(7,1),(13,1),(41,1)],37,9⟩,
  ⟨[(3,2),(7,1),(13,1),(43,1)],37,8⟩,
  ⟨[(3,2),(7,1),(13,1),(47,1)],37,8⟩,
  ⟨[(3,2),(7,1),(13,1),(53,1)],37,8⟩,
  ⟨[(3,2),(7,1),(13,1),(59,1)],58,9⟩,
  ⟨[(3,2),(7,1),(13,1),(61,1)],58,9⟩,
  ⟨[(3,2),(7,1),(13,1),(67,1)],58,9⟩,
  ⟨[(3,2),(7,1),(13,1),(71,1)],58,9⟩,
  ⟨[(3,2),(7,1),(13,1),(73,1)],79,10⟩,
  ⟨[(3,2),(7,1),(13,1),(79,1)],79,10⟩,
  ⟨[(3,2),(7,1),(17,1),(19,1)],16,8⟩,
  ⟨[(3,2),(7,1),(17,1),(23,1)],16,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows23 : List Row := [
  ⟨[(3,2),(7,1),(17,1),(29,1)],45,9⟩,
  ⟨[(3,2),(7,1),(17,1),(31,1)],24,9⟩,
  ⟨[(3,2),(7,1),(17,1),(37,1)],44,9⟩,
  ⟨[(3,2),(7,1),(17,1),(41,1)],57,10⟩,
  ⟨[(3,2),(7,1),(17,1),(43,1)],87,10⟩,
  ⟨[(3,2),(7,1),(17,1),(47,1)],54,10⟩,
  ⟨[(3,2),(7,1),(17,1),(53,1)],45,8⟩,
  ⟨[(3,2),(7,1),(17,1),(59,1)],66,11⟩,
  ⟨[(3,2),(7,1),(17,1),(61,1)],57,9⟩,
  ⟨[(3,2),(7,1),(19,1),(23,1)],19,8⟩,
  ⟨[(3,2),(7,1),(19,1),(29,1)],19,9⟩,
  ⟨[(3,2),(7,1),(19,1),(31,1)],47,9⟩,
  ⟨[(3,2),(7,1),(19,1),(37,1)],56,10⟩,
  ⟨[(3,2),(7,1),(19,1),(41,1)],56,10⟩,
  ⟨[(3,2),(7,1),(19,1),(43,1)],46,8⟩,
  ⟨[(3,2),(7,1),(19,1),(47,1)],63,10⟩,
  ⟨[(3,2),(7,1),(19,1),(53,1)],56,11⟩,
  ⟨[(3,2),(7,1),(19,1),(59,1)],56,10⟩,
  ⟨[(3,2),(7,1),(23,1),(29,1)],19,9⟩,
  ⟨[(3,2),(7,1),(23,1),(31,1)],50,9⟩,
  ⟨[(3,2),(7,1),(23,1),(37,1)],19,7⟩,
  ⟨[(3,2),(7,1),(23,1),(41,1)],60,10⟩,
  ⟨[(3,2),(7,1),(23,1),(43,1)],59,10⟩,
  ⟨[(3,2),(7,1),(23,1),(47,1)],66,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows24 : List Row := [
  ⟨[(3,2),(7,1),(23,1),(53,1)],69,10⟩,
  ⟨[(3,2),(7,1),(29,1),(31,1)],87,11⟩,
  ⟨[(3,2),(7,1),(29,1),(37,1)],90,11⟩,
  ⟨[(3,2),(7,1),(29,1),(41,1)],69,9⟩,
  ⟨[(3,2),(7,1),(29,1),(43,1)],87,10⟩,
  ⟨[(3,2),(7,1),(29,1),(47,1)],66,10⟩,
  ⟨[(3,2),(7,1),(31,1),(37,1)],87,11⟩,
  ⟨[(3,2),(7,1),(31,1),(41,1)],100,11⟩,
  ⟨[(3,2),(7,1),(31,1),(43,1)],121,11⟩,
  ⟨[(3,2),(7,1),(31,1),(47,1)],50,9⟩,
  ⟨[(3,2),(7,1),(37,1),(41,1)],147,11⟩,
  ⟨[(3,2),(7,1),(37,1),(43,1)],99,11⟩,
  ⟨[(3,2),(7,1),(41,1),(43,1)],103,11⟩,
  ⟨[(3,2),(11,1),(13,1),(17,1)],36,8⟩,
  ⟨[(3,2),(11,1),(13,1),(19,1)],39,9⟩,
  ⟨[(3,2),(11,1),(13,1),(23,1)],42,9⟩,
  ⟨[(3,2),(11,1),(13,1),(29,1)],36,9⟩,
  ⟨[(3,2),(11,1),(13,1),(31,1)],39,10⟩,
  ⟨[(3,2),(11,1),(13,1),(37,1)],118,10⟩,
  ⟨[(3,2),(11,1),(13,1),(41,1)],80,10⟩,
  ⟨[(3,2),(11,1),(13,1),(43,1)],79,10⟩,
  ⟨[(3,2),(11,1),(17,1),(19,1)],36,9⟩,
  ⟨[(3,2),(11,1),(17,1),(23,1)],59,9⟩,
  ⟨[(3,2),(11,1),(17,1),(29,1)],36,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows25 : List Row := [
  ⟨[(3,2),(11,1),(17,1),(31,1)],40,9⟩,
  ⟨[(3,2),(11,1),(17,1),(37,1)],87,10⟩,
  ⟨[(3,2),(11,1),(19,1),(23,1)],75,10⟩,
  ⟨[(3,2),(11,1),(19,1),(29,1)],36,8⟩,
  ⟨[(3,2),(11,1),(19,1),(31,1)],83,10⟩,
  ⟨[(3,2),(11,1),(19,1),(37,1)],36,8⟩,
  ⟨[(3,2),(11,1),(23,1),(29,1)],59,9⟩,
  ⟨[(3,2),(11,1),(23,1),(31,1)],119,11⟩,
  ⟨[(3,2),(11,1),(29,1),(31,1)],209,12⟩,
  ⟨[(3,2),(13,1),(17,1),(19,1)],48,10⟩,
  ⟨[(3,2),(13,1),(17,1),(23,1)],59,10⟩,
  ⟨[(3,2),(13,1),(17,1),(29,1)],76,10⟩,
  ⟨[(3,2),(13,1),(17,1),(31,1)],90,10⟩,
  ⟨[(3,2),(13,1),(19,1),(23,1)],51,9⟩,
  ⟨[(3,2),(13,1),(19,1),(29,1)],64,9⟩,
  ⟨[(3,2),(13,1),(19,1),(31,1)],79,10⟩,
  ⟨[(3,2),(13,1),(23,1),(29,1)],207,12⟩,
  ⟨[(3,2),(17,1),(19,1),(23,1)],66,10⟩,
  ⟨[(3,2),(17,1),(19,1),(29,1),(31,1)],26,7⟩,
  ⟨[(3,3),(5,1),(13,1),(37,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(41,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(43,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(47,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(53,1)],12,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows26 : List Row := [
  ⟨[(3,3),(5,1),(13,1),(59,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(61,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(67,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(71,1)],12,7⟩,
  ⟨[(3,3),(5,1),(13,1),(73,1)],12,7⟩,
  ⟨[(3,3),(5,1),(17,1),(37,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(41,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(43,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(47,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(53,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(59,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(61,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(67,1)],12,6⟩,
  ⟨[(3,3),(5,1),(17,1),(71,1)],12,6⟩,
  ⟨[(3,3),(5,1),(19,1),(43,1)],27,8⟩,
  ⟨[(3,3),(5,1),(19,1),(47,1)],27,8⟩,
  ⟨[(3,3),(5,1),(19,1),(53,1)],27,8⟩,
  ⟨[(3,3),(5,1),(19,1),(59,1)],27,8⟩,
  ⟨[(3,3),(5,1),(19,1),(61,1)],27,8⟩,
  ⟨[(3,3),(5,1),(19,1),(67,1)],27,8⟩,
  ⟨[(3,3),(5,1),(19,1),(71,1)],27,8⟩,
  ⟨[(3,3),(5,1),(29,1),(31,1)],27,7⟩,
  ⟨[(3,3),(5,1),(29,1),(37,1)],27,9⟩,
  ⟨[(3,3),(5,1),(29,1),(41,1)],68,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows27 : List Row := [
  ⟨[(3,3),(5,1),(29,1),(43,1)],27,8⟩,
  ⟨[(3,3),(5,1),(29,1),(47,1)],27,9⟩,
  ⟨[(3,3),(5,1),(29,1),(53,1)],27,9⟩,
  ⟨[(3,3),(5,1),(29,1),(59,1)],27,9⟩,
  ⟨[(3,3),(5,1),(29,1),(61,1)],27,9⟩,
  ⟨[(3,3),(5,1),(29,1),(67,1)],27,9⟩,
  ⟨[(3,3),(5,1),(31,1),(41,1)],39,8⟩,
  ⟨[(3,3),(5,1),(31,1),(43,1)],39,9⟩,
  ⟨[(3,3),(5,1),(31,1),(47,1)],39,8⟩,
  ⟨[(3,3),(5,1),(31,1),(53,1)],39,8⟩,
  ⟨[(3,3),(5,1),(31,1),(59,1)],39,8⟩,
  ⟨[(3,3),(5,1),(31,1),(61,1)],39,9⟩,
  ⟨[(3,3),(5,1),(31,1),(67,1)],39,9⟩,
  ⟨[(3,3),(5,1),(37,1),(41,1)],35,9⟩,
  ⟨[(3,3),(5,1),(37,1),(43,1)],35,8⟩,
  ⟨[(3,3),(5,1),(37,1),(47,1)],35,9⟩,
  ⟨[(3,3),(5,1),(37,1),(53,1)],35,9⟩,
  ⟨[(3,3),(5,1),(37,1),(59,1)],35,9⟩,
  ⟨[(3,3),(5,1),(37,1),(61,1)],35,9⟩,
  ⟨[(3,3),(5,1),(41,1),(43,1)],39,10⟩,
  ⟨[(3,3),(5,1),(41,1),(47,1)],39,10⟩,
  ⟨[(3,3),(5,1),(41,1),(53,1)],162,12⟩,
  ⟨[(3,3),(5,1),(41,1),(59,1)],39,9⟩,
  ⟨[(3,3),(5,1),(41,1),(61,1)],39,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows28 : List Row := [
  ⟨[(3,3),(5,1),(43,1),(47,1)],39,10⟩,
  ⟨[(3,3),(5,1),(43,1),(53,1)],39,11⟩,
  ⟨[(3,3),(5,1),(43,1),(59,1)],39,8⟩,
  ⟨[(3,3),(5,1),(43,1),(61,1)],39,8⟩,
  ⟨[(3,3),(5,1),(47,1),(53,1)],39,10⟩,
  ⟨[(3,3),(5,1),(47,1),(59,1)],39,11⟩,
  ⟨[(3,3),(5,1),(47,1),(61,1)],39,8⟩,
  ⟨[(3,3),(5,1),(53,1),(59,1)],39,9⟩,
  ⟨[(3,3),(5,1),(53,1),(61,1)],39,9⟩,
  ⟨[(3,3),(5,1),(59,1),(61,1)],39,8⟩,
  ⟨[(3,3),(7,1),(11,1),(53,1)],27,8⟩,
  ⟨[(3,3),(7,1),(11,1),(61,1)],27,9⟩,
  ⟨[(3,3),(7,1),(11,1),(67,1)],27,9⟩,
  ⟨[(3,3),(7,1),(11,1),(71,1)],27,9⟩,
  ⟨[(3,3),(7,1),(13,1),(29,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(31,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(37,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(41,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(43,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(47,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(53,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(59,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(61,1)],19,7⟩,
  ⟨[(3,3),(7,1),(13,1),(67,1)],19,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows29 : List Row := [
  ⟨[(3,3),(7,1),(13,1),(71,1)],19,7⟩,
  ⟨[(3,3),(7,1),(17,1),(29,1)],24,7⟩,
  ⟨[(3,3),(7,1),(17,1),(37,1)],24,7⟩,
  ⟨[(3,3),(7,1),(17,1),(41,1)],24,8⟩,
  ⟨[(3,3),(7,1),(17,1),(43,1)],24,8⟩,
  ⟨[(3,3),(7,1),(17,1),(47,1)],24,9⟩,
  ⟨[(3,3),(7,1),(17,1),(53,1)],24,8⟩,
  ⟨[(3,3),(7,1),(17,1),(59,1)],24,8⟩,
  ⟨[(3,3),(7,1),(17,1),(61,1)],24,8⟩,
  ⟨[(3,3),(7,1),(17,1),(67,1)],24,8⟩,
  ⟨[(3,3),(7,1),(19,1),(31,1)],46,9⟩,
  ⟨[(3,3),(7,1),(19,1),(37,1)],43,9⟩,
  ⟨[(3,3),(7,1),(19,1),(41,1)],19,8⟩,
  ⟨[(3,3),(7,1),(19,1),(47,1)],46,9⟩,
  ⟨[(3,3),(7,1),(19,1),(53,1)],46,9⟩,
  ⟨[(3,3),(7,1),(19,1),(59,1)],46,9⟩,
  ⟨[(3,3),(7,1),(19,1),(61,1)],46,9⟩,
  ⟨[(3,3),(7,1),(19,1),(67,1)],46,9⟩,
  ⟨[(3,3),(7,1),(23,1),(31,1)],19,6⟩,
  ⟨[(3,3),(7,1),(23,1),(41,1)],19,6⟩,
  ⟨[(3,3),(7,1),(23,1),(43,1)],19,6⟩,
  ⟨[(3,3),(7,1),(23,1),(47,1)],19,6⟩,
  ⟨[(3,3),(7,1),(23,1),(53,1)],19,6⟩,
  ⟨[(3,3),(7,1),(23,1),(59,1)],19,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows30 : List Row := [
  ⟨[(3,3),(7,1),(23,1),(61,1)],19,9⟩,
  ⟨[(3,3),(7,1),(23,1),(67,1)],19,9⟩,
  ⟨[(3,3),(7,1),(29,1),(31,1)],27,7⟩,
  ⟨[(3,3),(7,1),(29,1),(37,1)],27,7⟩,
  ⟨[(3,3),(7,1),(29,1),(41,1)],27,7⟩,
  ⟨[(3,3),(7,1),(29,1),(43,1)],27,7⟩,
  ⟨[(3,3),(7,1),(29,1),(47,1)],27,8⟩,
  ⟨[(3,3),(7,1),(29,1),(53,1)],27,9⟩,
  ⟨[(3,3),(7,1),(29,1),(59,1)],27,9⟩,
  ⟨[(3,3),(7,1),(29,1),(61,1)],27,9⟩,
  ⟨[(3,3),(7,1),(31,1),(37,1)],27,8⟩,
  ⟨[(3,3),(7,1),(31,1),(41,1)],27,8⟩,
  ⟨[(3,3),(7,1),(31,1),(43,1)],46,9⟩,
  ⟨[(3,3),(7,1),(31,1),(47,1)],46,9⟩,
  ⟨[(3,3),(7,1),(31,1),(53,1)],46,9⟩,
  ⟨[(3,3),(7,1),(31,1),(59,1)],55,9⟩,
  ⟨[(3,3),(7,1),(31,1),(61,1)],55,9⟩,
  ⟨[(3,3),(7,1),(37,1),(41,1)],27,8⟩,
  ⟨[(3,3),(7,1),(37,1),(43,1)],43,8⟩,
  ⟨[(3,3),(7,1),(37,1),(47,1)],43,8⟩,
  ⟨[(3,3),(7,1),(37,1),(53,1)],43,9⟩,
  ⟨[(3,3),(7,1),(37,1),(59,1)],43,9⟩,
  ⟨[(3,3),(7,1),(41,1),(43,1)],27,7⟩,
  ⟨[(3,3),(7,1),(41,1),(47,1)],27,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows31 : List Row := [
  ⟨[(3,3),(7,1),(41,1),(53,1)],27,7⟩,
  ⟨[(3,3),(7,1),(41,1),(59,1)],27,8⟩,
  ⟨[(3,3),(7,1),(43,1),(47,1)],46,8⟩,
  ⟨[(3,3),(7,1),(43,1),(53,1)],46,8⟩,
  ⟨[(3,3),(7,1),(43,1),(59,1)],46,9⟩,
  ⟨[(3,3),(7,1),(47,1),(53,1)],46,11⟩,
  ⟨[(3,3),(11,1),(13,1),(19,1)],19,7⟩,
  ⟨[(3,3),(11,1),(13,1),(23,1)],30,8⟩,
  ⟨[(3,3),(11,1),(13,1),(31,1)],30,7⟩,
  ⟨[(3,3),(11,1),(13,1),(37,1)],36,8⟩,
  ⟨[(3,3),(11,1),(13,1),(41,1)],36,9⟩,
  ⟨[(3,3),(11,1),(13,1),(43,1)],36,9⟩,
  ⟨[(3,3),(11,1),(13,1),(47,1)],36,9⟩,
  ⟨[(3,3),(11,1),(13,1),(53,1)],36,9⟩,
  ⟨[(3,3),(11,1),(17,1),(23,1)],26,7⟩,
  ⟨[(3,3),(11,1),(17,1),(31,1)],26,9⟩,
  ⟨[(3,3),(11,1),(17,1),(37,1)],36,8⟩,
  ⟨[(3,3),(11,1),(17,1),(41,1)],77,10⟩,
  ⟨[(3,2),(11,1),(17,1),(43,1)],50,9⟩,
  ⟨[(3,3),(11,1),(19,1),(23,1)],26,7⟩,
  ⟨[(3,3),(11,1),(19,1),(31,1)],27,7⟩,
  ⟨[(3,3),(11,1),(19,1),(41,1)],36,8⟩,
  ⟨[(3,3),(11,1),(19,1),(43,1)],36,9⟩,
  ⟨[(3,3),(11,1),(23,1),(31,1)],50,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows32 : List Row := [
  ⟨[(3,3),(11,1),(23,1),(37,1)],56,9⟩,
  ⟨[(3,3),(11,1),(23,1),(41,1)],59,9⟩,
  ⟨[(3,3),(11,1),(29,1),(31,1)],27,7⟩,
  ⟨[(3,3),(11,1),(29,1),(37,1)],96,12⟩,
  ⟨[(3,3),(11,1),(31,1),(37,1)],87,10⟩,
  ⟨[(3,3),(13,1),(17,1),(19,1)],39,8⟩,
  ⟨[(3,3),(13,1),(17,1),(23,1)],39,8⟩,
  ⟨[(3,3),(13,1),(17,1),(29,1)],36,8⟩,
  ⟨[(3,3),(13,1),(17,1),(31,1)],47,9⟩,
  ⟨[(3,3),(13,1),(17,1),(37,1)],36,8⟩,
  ⟨[(3,2),(13,1),(17,1),(41,1)],156,11⟩,
  ⟨[(3,3),(13,1),(19,1),(23,1)],39,9⟩,
  ⟨[(3,3),(13,1),(19,1),(29,1)],35,8⟩,
  ⟨[(3,3),(13,1),(19,1),(31,1)],39,8⟩,
  ⟨[(3,3),(13,1),(19,1),(37,1)],35,8⟩,
  ⟨[(3,3),(13,1),(23,1),(29,1)],59,9⟩,
  ⟨[(3,3),(13,1),(23,1),(31,1)],39,8⟩,
  ⟨[(3,3),(13,1),(23,1),(37,1)],59,10⟩,
  ⟨[(3,3),(13,1),(29,1),(31,1)],25,7⟩,
  ⟨[(3,3),(17,1),(19,1),(29,1)],63,9⟩,
  ⟨[(3,3),(17,1),(19,1),(31,1)],66,10⟩,
  ⟨[(3,3),(17,1),(23,1),(29,1)],35,8⟩,
  ⟨[(3,3),(17,1),(23,1),(31,1)],66,9⟩,
  ⟨[(3,3),(19,1),(23,1),(29,1)],45,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rows33 : List Row := [
  ⟨[(3,4),(5,1),(41,1),(53,1)],80,11⟩,
  ⟨[(3,3),(11,1),(13,1),(59,1)],36,9⟩,
  ⟨[(3,3),(11,1),(17,1),(47,1)],50,9⟩,
  ⟨[(3,3),(11,1),(23,1),(43,1)],50,9⟩,
  ⟨[(3,4),(11,1),(29,1),(37,1)],56,9⟩,
  ⟨[(3,3),(11,1),(29,1),(41,1)],59,9⟩,
  ⟨[(3,4),(11,1),(31,1),(41,1)],67,10⟩,
  ⟨[(3,4),(13,1),(17,1),(41,1)],47,8⟩,
  ⟨[(3,3),(13,1),(17,1),(43,1)],39,8⟩,
  ⟨[(3,3),(13,1),(19,1),(41,1)],39,8⟩,
  ⟨[(3,3),(13,1),(29,1),(37,1)],59,9⟩,
  ⟨[(3,3),(13,1),(31,1),(37,1)],34,8⟩,
  ⟨[(3,3),(17,1),(19,1),(37,1)],63,10⟩,
  ⟨[(3,3),(17,1),(29,1),(31,1)],26,7⟩,
  ⟨[(3,3),(19,1),(23,1),(31,1)],76,10⟩,
  ⟨[(3,3),(13,1),(23,1),(41,1)],48,9⟩]


end OMA.WeirdTwelve.LookupBank

namespace OMA.WeirdTwelve
open SeedKernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def rowBlock : ℕ → List Row
  | 0 => LookupBank.rows0
  | 1 => LookupBank.rows1
  | 2 => LookupBank.rows2
  | 3 => LookupBank.rows3
  | 4 => LookupBank.rows4
  | 5 => LookupBank.rows5
  | 6 => LookupBank.rows6
  | 7 => LookupBank.rows7
  | 8 => LookupBank.rows8
  | 9 => LookupBank.rows9
  | 10 => LookupBank.rows10
  | 11 => LookupBank.rows11
  | 12 => LookupBank.rows12
  | 13 => LookupBank.rows13
  | 14 => LookupBank.rows14
  | 15 => LookupBank.rows15
  | 16 => LookupBank.rows16
  | 17 => LookupBank.rows17
  | 18 => LookupBank.rows18
  | 19 => LookupBank.rows19
  | 20 => LookupBank.rows20
  | 21 => LookupBank.rows21
  | 22 => LookupBank.rows22
  | 23 => LookupBank.rows23
  | 24 => LookupBank.rows24
  | 25 => LookupBank.rows25
  | 26 => LookupBank.rows26
  | 27 => LookupBank.rows27
  | 28 => LookupBank.rows28
  | 29 => LookupBank.rows29
  | 30 => LookupBank.rows30
  | 31 => LookupBank.rows31
  | 32 => LookupBank.rows32
  | 33 => LookupBank.rows33
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def indexedRow? (i : ℕ) : Option Row := (rowBlock (i/24))[i%24]?

end OMA.WeirdTwelve

namespace OMA.WeirdTwelve
open OMA.WeirdSeven SeedKernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded0 : Array (ℕ × ℕ) := #[
  (274809739,0),
  (274809741,1),
  (274809745,2),
  (274809747,3),
  (274809751,4),
  (274809757,5),
  (274809759,6),
  (274809765,7),
  (274809769,8),
  (274809771,9),
  (274809775,10),
  (274809781,11),
  (274809787,12),
  (274809789,13),
  (274809795,14),
  (274810253,62),
  (274810257,63),
  (274810259,64),
  (274810263,65),
  (274810269,66),
  (274810271,67),
  (274810277,68),
  (274810281,69),
  (274810283,70),
  (274810513,126),
  (274810515,127),
  (274810519,128),
  (274810525,129),
  (274810527,130),
  (274810533,131),
  (274810537,132),
  (274811031,184)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded1 : Array (ℕ × ℕ) := #[
  (274843021,329),
  (274843025,330),
  (274843027,331),
  (274843031,332),
  (274843039,338),
  (274843045,339),
  (274843281,341),
  (274843283,342),
  (274843287,343),
  (274843293,344),
  (543245715,380),
  (543245719,381),
  (543245725,382),
  (543245727,383),
  (543245733,384),
  (543245737,385),
  (543245739,386),
  (543245743,387),
  (543245749,388),
  (543245755,389),
  (543245757,390),
  (543245763,391),
  (543245767,392),
  (543245769,393),
  (543245775,394),
  (543245779,395),
  (543245785,396),
  (543245969,397),
  (543245971,398),
  (543245975,399),
  (543245981,400),
  (543245983,401)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded2 : Array (ℕ × ℕ) := #[
  (543245989,402),
  (543245993,403),
  (543245995,404),
  (543245999,405),
  (543246005,406),
  (543246011,407),
  (543246013,408),
  (543246019,409),
  (543246023,410),
  (543246025,411),
  (543246031,412),
  (543246035,413),
  (543246483,414),
  (543246487,415),
  (543246493,416),
  (543246495,417),
  (543246501,418),
  (543246505,419),
  (543246507,420),
  (543246511,421),
  (543246517,422),
  (543246523,423),
  (543246525,424),
  (543246531,425),
  (543246535,426),
  (543246537,427),
  (543246543,428),
  (543246547,429),
  (543246743,430),
  (543246749,431),
  (543246751,432),
  (543246757,433)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded3 : Array (ℕ × ℕ) := #[
  (543246761,434),
  (543246763,435),
  (543246767,436),
  (543246773,437),
  (543246779,438),
  (543246781,439),
  (543246787,440),
  (543246791,441),
  (543246793,442),
  (543246799,443),
  (543247261,444),
  (543247263,445),
  (543247269,446),
  (543247273,447),
  (543247275,448),
  (543247279,449),
  (543247285,450),
  (543247291,451),
  (543247293,452),
  (543247299,453),
  (543247303,454),
  (543247305,455),
  (543247311,456),
  (543248031,457),
  (543248037,458),
  (543248041,459),
  (543248043,460),
  (543248047,461),
  (543248053,462),
  (543248059,463),
  (543248061,464),
  (543248067,465)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded4 : Array (ℕ × ℕ) := #[
  (543248071,466),
  (543248073,467),
  (543248293,468),
  (543248297,469),
  (543248299,470),
  (543248303,471),
  (543248309,472),
  (543248315,473),
  (543248317,474),
  (543248323,475),
  (543248327,476),
  (543248329,477),
  (543249065,478),
  (543249067,479),
  (543249071,480),
  (543249077,481),
  (543249083,482),
  (543249085,483),
  (543249091,484),
  (543249095,485),
  (543249097,486),
  (543249579,487),
  (543249583,488),
  (543249589,489),
  (543249595,490),
  (543249597,491),
  (543249603,492),
  (543249607,493),
  (543249609,494),
  (543249839,495),
  (543249845,496),
  (543249851,497)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded5 : Array (ℕ × ℕ) := #[
  (543249853,498),
  (543249859,499),
  (543249863,500),
  (543249865,501),
  (543250357,502),
  (543250363,503),
  (543250365,504),
  (543250371,505),
  (543250375,506),
  (543251131,507),
  (543251133,508),
  (543251139,509),
  (543251143,510),
  (543251901,511),
  (543251907,512),
  (543251911,513),
  (543252163,514),
  (543252167,515),
  (543252935,516),
  (543278477,517),
  (543278481,518),
  (543278483,519),
  (543278487,520),
  (543278493,521),
  (543278495,522),
  (543278501,523),
  (543278505,524),
  (543278507,525),
  (543278511,526),
  (543278517,527),
  (543278523,528),
  (543278525,529)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded6 : Array (ℕ × ℕ) := #[
  (543278531,530),
  (543278535,531),
  (543278537,532),
  (543278543,533),
  (543278547,534),
  (543278737,535),
  (543278739,342),
  (543278743,536),
  (543278749,537),
  (543278751,538),
  (543278757,539),
  (543278761,540),
  (543278763,541),
  (543278767,542),
  (543278773,543),
  (543278779,544),
  (543278781,545),
  (543278787,546),
  (543278791,547),
  (543278793,548),
  (543278799,549),
  (543279251,550),
  (543279255,551),
  (543279261,552),
  (543279263,553),
  (543279269,554),
  (543279273,555),
  (543279275,556),
  (543279279,557),
  (543279285,558),
  (543279291,559),
  (543279293,560)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded7 : Array (ℕ × ℕ) := #[
  (543279511,561),
  (543279517,562),
  (543279519,563),
  (543279525,564),
  (543279529,565),
  (543279531,566),
  (543279535,567),
  (543279541,568),
  (543279547,569),
  (543280029,570),
  (543280031,571),
  (543280037,572),
  (543280041,573),
  (543280043,574),
  (543280047,575),
  (543280053,576),
  (543280799,577),
  (543280805,578),
  (543280809,579),
  (543280811,580),
  (543280815,581),
  (543281061,582),
  (543281065,583),
  (543281067,584),
  (543281071,585),
  (543281833,586),
  (543281835,587),
  (543282347,588),
  (543344273,589),
  (543344275,590),
  (543344279,591),
  (543344285,592)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded8 : Array (ℕ × ℕ) := #[
  (543344287,593),
  (543344293,594),
  (543344297,595),
  (543344299,596),
  (543344787,597),
  (543344791,598),
  (543344797,599),
  (543344799,600),
  (543344805,601),
  (543345047,602),
  (543345053,603),
  (543345055,604),
  (543345061,605),
  (543345565,606),
  (543345567,607),
  (543346335,608),
  (543377555,609),
  (543377559,610),
  (543377565,611),
  (543377567,612),
  (543377815,613),
  (543377821,614),
  (543377823,615),
  (543378333,616),
  (543443351,617),
  (811681189,384),
  (811681193,385),
  (811681195,386),
  (811681199,387),
  (811681205,388),
  (811681211,389),
  (811681213,390)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded9 : Array (ℕ × ℕ) := #[
  (811681219,391),
  (811681223,392),
  (811681225,393),
  (811681431,399),
  (811681437,400),
  (811681439,401),
  (811681445,619),
  (811681449,620),
  (811681451,621),
  (811681455,622),
  (811681461,623),
  (811681467,624),
  (811681469,625),
  (811681475,626),
  (811681479,627),
  (811681481,628),
  (811681939,414),
  (811681943,415),
  (811681949,416),
  (811681951,417),
  (811681957,629),
  (811681961,630),
  (811681963,631),
  (811681967,632),
  (811681973,633),
  (811681979,634),
  (811681981,635),
  (811681987,636),
  (811681991,637),
  (811682199,430),
  (811682205,431),
  (811682207,432)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded10 : Array (ℕ × ℕ) := #[
  (811682213,433),
  (811682217,434),
  (811682219,638),
  (811682223,639),
  (811682229,640),
  (811682235,641),
  (811682237,642),
  (811682243,643),
  (811682247,644),
  (811682717,444),
  (811682719,445),
  (811682725,446),
  (811682729,447),
  (811682731,448),
  (811682735,449),
  (811682741,450),
  (811682747,451),
  (811682749,452),
  (811682755,453),
  (811683487,645),
  (811683493,646),
  (811683497,647),
  (811683499,648),
  (811683503,649),
  (811683509,650),
  (811683515,651),
  (811683517,652),
  (811683523,653),
  (811683749,468),
  (811683753,654),
  (811683755,655),
  (811683759,656)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded11 : Array (ℕ × ℕ) := #[
  (811683765,657),
  (811683771,658),
  (811683773,659),
  (811683779,660),
  (811684521,661),
  (811684523,662),
  (811684527,663),
  (811684533,664),
  (811684539,665),
  (811684541,666),
  (811685035,667),
  (811685039,668),
  (811685045,669),
  (811685051,670),
  (811685053,671),
  (811685295,672),
  (811685301,673),
  (811685307,674),
  (811685309,675),
  (811685813,676),
  (811685819,677),
  (811685821,678),
  (811686587,679),
  (811686589,680),
  (811687357,681),
  (811713933,517),
  (811713937,518),
  (811713939,519),
  (811713943,520),
  (811713949,521),
  (811713951,522),
  (811713957,523)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded12 : Array (ℕ × ℕ) := #[
  (811713961,524),
  (811713963,525),
  (811713967,526),
  (811713973,682),
  (811713979,528),
  (811713981,683),
  (811713987,684),
  (811713991,685),
  (811714193,535),
  (811714195,342),
  (811714199,536),
  (811714205,686),
  (811714207,687),
  (811714213,688),
  (811714217,689),
  (811714219,690),
  (811714223,691),
  (811714229,692),
  (811714235,693),
  (811714237,694),
  (811714243,695),
  (811714247,696),
  (811714707,550),
  (811714711,551),
  (811714717,697),
  (811714719,553),
  (811714725,698),
  (811714729,699),
  (811714731,700),
  (811714735,701),
  (811714741,702),
  (811714747,703)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded13 : Array (ℕ × ℕ) := #[
  (811714749,704),
  (811714755,705),
  (811714967,561),
  (811714973,562),
  (811714975,706),
  (811714981,707),
  (811714985,708),
  (811714987,566),
  (811714991,709),
  (811714997,710),
  (811715003,711),
  (811715005,712),
  (811715011,713),
  (811715485,570),
  (811715487,714),
  (811715493,572),
  (811715497,715),
  (811715499,716),
  (811715503,717),
  (811715509,718),
  (811715515,719),
  (811715517,720),
  (811715523,721),
  (811716255,722),
  (811716261,723),
  (811716265,724),
  (811716267,725),
  (811716271,726),
  (811716277,727),
  (811716283,728),
  (811716285,729),
  (811716517,730)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded14 : Array (ℕ × ℕ) := #[
  (811716521,731),
  (811716523,732),
  (811716527,733),
  (811716533,734),
  (811716539,735),
  (811716541,736),
  (811717289,737),
  (811717291,738),
  (811717295,739),
  (811717301,740),
  (811717307,741),
  (811717803,742),
  (811717807,743),
  (811717813,744),
  (811717819,745),
  (811718063,746),
  (811718069,747),
  (811718075,748),
  (811718581,749),
  (811779729,589),
  (811779731,750),
  (811779735,751),
  (811779741,592),
  (811779743,752),
  (811779749,753),
  (811779753,754),
  (811779755,755),
  (811779759,756),
  (811779765,757),
  (811780243,597),
  (811780247,758),
  (811780253,599)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded15 : Array (ℕ × ℕ) := #[
  (811780255,759),
  (811780261,760),
  (811780265,761),
  (811780267,762),
  (811780503,763),
  (811780509,603),
  (811780511,764),
  (811780517,605),
  (811780521,765),
  (811780523,766),
  (811781021,606),
  (811781023,767),
  (811781029,768),
  (811781033,769),
  (811781791,770),
  (811781797,771),
  (811782053,772),
  (811813011,773),
  (811813015,774),
  (811813021,775),
  (811813023,776),
  (811813029,777),
  (811813033,778),
  (811813271,779),
  (811813277,780),
  (811813279,781),
  (811813285,782),
  (811813789,783),
  (811813791,784),
  (811813797,785),
  (811814559,786),
  (811878807,617)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded16 : Array (ℕ × ℕ) := #[
  (811878813,787),
  (811878815,788),
  (811879325,789),
  (811879327,790),
  (811912093,791),
  (1080116655,387),
  (1080116661,388),
  (1080116667,389),
  (1080116669,390),
  (1080116675,391),
  (1080116893,400),
  (1080116895,401),
  (1080116901,619),
  (1080116905,620),
  (1080116907,621),
  (1080116911,622),
  (1080116917,623),
  (1080116923,624),
  (1080116925,625),
  (1080117395,414),
  (1080117399,415),
  (1080117405,416),
  (1080117407,417),
  (1080117413,629),
  (1080117417,630),
  (1080117419,631),
  (1080117423,632),
  (1080117429,633),
  (1080117435,634),
  (1080117437,635),
  (1080117655,430),
  (1080117661,431)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded17 : Array (ℕ × ℕ) := #[
  (1080117663,432),
  (1080117669,433),
  (1080117673,434),
  (1080117675,638),
  (1080117679,639),
  (1080117685,640),
  (1080117691,641),
  (1080117693,642),
  (1080118173,444),
  (1080118175,445),
  (1080118181,446),
  (1080118185,447),
  (1080118187,448),
  (1080118191,449),
  (1080118197,450),
  (1080118203,451),
  (1080118943,645),
  (1080118949,646),
  (1080118953,647),
  (1080118955,648),
  (1080118959,649),
  (1080118965,650),
  (1080118971,651),
  (1080119205,468),
  (1080119209,654),
  (1080119211,655),
  (1080119215,656),
  (1080119221,657),
  (1080119227,658),
  (1080119977,661),
  (1080119979,662),
  (1080119983,663)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded18 : Array (ℕ × ℕ) := #[
  (1080119989,664),
  (1080120491,667),
  (1080120495,668),
  (1080120501,792),
  (1080120751,672),
  (1080120757,673),
  (1080121269,676),
  (1080149393,518),
  (1080149395,519),
  (1080149399,520),
  (1080149405,521),
  (1080149407,522),
  (1080149413,523),
  (1080149417,524),
  (1080149419,525),
  (1080149423,526),
  (1080149429,682),
  (1080149435,528),
  (1080149437,683),
  (1080149649,535),
  (1080149651,342),
  (1080149655,536),
  (1080149661,686),
  (1080149663,687),
  (1080149669,688),
  (1080149673,689),
  (1080149675,690),
  (1080149679,691),
  (1080149685,692),
  (1080149691,693),
  (1080149693,694),
  (1080150163,550)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded19 : Array (ℕ × ℕ) := #[
  (1080150167,551),
  (1080150173,697),
  (1080150175,553),
  (1080150181,698),
  (1080150185,699),
  (1080150187,700),
  (1080150191,701),
  (1080150197,702),
  (1080150203,703),
  (1080150423,561),
  (1080150429,562),
  (1080150431,706),
  (1080150437,707),
  (1080150441,708),
  (1080150443,566),
  (1080150447,709),
  (1080150453,710),
  (1080150459,711),
  (1080150941,570),
  (1080150943,714),
  (1080150949,572),
  (1080150953,715),
  (1080150955,716),
  (1080150959,717),
  (1080150965,718),
  (1080150971,719),
  (1080151711,722),
  (1080151717,723),
  (1080151721,724),
  (1080151723,725),
  (1080151727,726),
  (1080151733,727)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded20 : Array (ℕ × ℕ) := #[
  (1080151973,730),
  (1080151977,731),
  (1080151979,732),
  (1080151983,733),
  (1080151989,734),
  (1080152745,737),
  (1080152747,738),
  (1080152751,739),
  (1080152757,740),
  (1080153259,742),
  (1080153263,743),
  (1080153269,744),
  (1080153519,746),
  (1080153525,747),
  (1080215185,589),
  (1080215187,750),
  (1080215191,751),
  (1080215197,592),
  (1080215199,752),
  (1080215205,753),
  (1080215209,754),
  (1080215211,755),
  (1080215215,756),
  (1080215221,757),
  (1080215227,793),
  (1080215699,597),
  (1080215703,758),
  (1080215709,599),
  (1080215711,759),
  (1080215717,760),
  (1080215721,761),
  (1080215723,762)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded21 : Array (ℕ × ℕ) := #[
  (1080215727,794),
  (1080215959,763),
  (1080215965,603),
  (1080215967,764),
  (1080215973,605),
  (1080215977,765),
  (1080215979,766),
  (1080216477,606),
  (1080216479,767),
  (1080216485,768),
  (1080216489,769),
  (1080216491,795),
  (1080217247,770),
  (1080217253,796),
  (1080217257,797),
  (1080217509,772),
  (1080217513,798),
  (1080248467,773),
  (1080248471,774),
  (1080248477,775),
  (1080248479,776),
  (1080248485,777),
  (1080248489,799),
  (1080248491,800),
  (1080248727,779),
  (1080248733,780),
  (1080248735,781),
  (1080248741,782),
  (1080248745,801),
  (1080249245,783),
  (1080249247,784),
  (1080249253,785)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded22 : Array (ℕ × ℕ) := #[
  (1080250015,786),
  (1080250021,802),
  (1080250277,803),
  (1080314263,617),
  (1080314269,787),
  (1080314271,788),
  (1080314277,804),
  (1080314781,789),
  (1080314783,790),
  (1080315551,805),
  (1080347549,791),
  (1080347551,806),
  (1348552117,388),
  (1348552123,389),
  (1348552351,401),
  (1348552357,619),
  (1348552361,620),
  (1348552363,621),
  (1348552367,622),
  (1348552373,623),
  (1348552855,415),
  (1348552861,416),
  (1348552863,417),
  (1348552869,629),
  (1348552873,630),
  (1348552875,631),
  (1348552879,632),
  (1348552885,633),
  (1348553111,430),
  (1348553117,431),
  (1348553119,432),
  (1348553125,433)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded23 : Array (ℕ × ℕ) := #[
  (1348553129,434),
  (1348553131,638),
  (1348553135,639),
  (1348553141,640),
  (1348553629,444),
  (1348553631,445),
  (1348553637,446),
  (1348553641,447),
  (1348553643,448),
  (1348553647,449),
  (1348554399,645),
  (1348554405,646),
  (1348554409,647),
  (1348554411,648),
  (1348554415,649),
  (1348554661,468),
  (1348554665,654),
  (1348554667,655),
  (1348554671,656),
  (1348555433,661),
  (1348555435,662),
  (1348555439,663),
  (1348555947,667),
  (1348584849,518),
  (1348584851,519),
  (1348584855,520),
  (1348584861,521),
  (1348584863,522),
  (1348584869,523),
  (1348584873,524),
  (1348584875,525),
  (1348584879,526)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded24 : Array (ℕ × ℕ) := #[
  (1348584885,682),
  (1348585105,535),
  (1348585107,342),
  (1348585111,536),
  (1348585117,686),
  (1348585119,687),
  (1348585125,688),
  (1348585129,689),
  (1348585131,690),
  (1348585135,691),
  (1348585141,692),
  (1348585619,550),
  (1348585623,551),
  (1348585629,697),
  (1348585631,553),
  (1348585637,698),
  (1348585641,699),
  (1348585643,700),
  (1348585647,701),
  (1348585879,561),
  (1348585885,562),
  (1348585887,706),
  (1348585893,707),
  (1348585897,708),
  (1348585899,566),
  (1348585903,709),
  (1348586397,570),
  (1348586399,714),
  (1348586405,572),
  (1348586409,715),
  (1348586411,716),
  (1348586415,717)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded25 : Array (ℕ × ℕ) := #[
  (1348587167,722),
  (1348587173,723),
  (1348587177,724),
  (1348587179,725),
  (1348587429,730),
  (1348587433,731),
  (1348587435,732),
  (1348588201,737),
  (1348588203,738),
  (1348588715,742),
  (1348650641,589),
  (1348650643,750),
  (1348650647,751),
  (1348650653,592),
  (1348650655,752),
  (1348650661,753),
  (1348650665,754),
  (1348650667,755),
  (1348650671,756),
  (1348651155,597),
  (1348651159,758),
  (1348651165,599),
  (1348651167,759),
  (1348651173,760),
  (1348651177,761),
  (1348651179,762),
  (1348651183,794),
  (1348651415,763),
  (1348651421,603),
  (1348651423,764),
  (1348651429,605),
  (1348651433,765)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded26 : Array (ℕ × ℕ) := #[
  (1348651435,766),
  (1348651933,606),
  (1348651935,767),
  (1348651941,768),
  (1348651945,769),
  (1348651947,795),
  (1348652703,770),
  (1348652709,796),
  (1348652713,797),
  (1348652965,772),
  (1348652969,798),
  (1348683923,773),
  (1348683927,774),
  (1348683933,775),
  (1348683935,776),
  (1348683941,777),
  (1348683945,799),
  (1348683947,800),
  (1348684183,779),
  (1348684189,780),
  (1348684191,781),
  (1348684197,782),
  (1348684201,801),
  (1348684701,783),
  (1348684703,784),
  (1348684709,785),
  (1348684713,807),
  (1348685471,786),
  (1348685477,802),
  (1348685733,803),
  (1348749719,617),
  (1348749725,787)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded27 : Array (ℕ × ℕ) := #[
  (1348749727,788),
  (1348749733,804),
  (1348750237,789),
  (1348750239,790),
  (1348751007,805),
  (1348783005,791),
  (1348783007,806),
  (1616987813,619),
  (1616987817,620),
  (1616987819,621),
  (1616987823,622),
  (1616988311,415),
  (1616988317,416),
  (1616988319,417),
  (1616988325,629),
  (1616988329,630),
  (1616988331,631),
  (1616988567,430),
  (1616988573,431),
  (1616988575,432),
  (1616988581,433),
  (1616988585,434),
  (1616988587,638),
  (1616989085,444),
  (1616989087,445),
  (1616989093,446),
  (1616989097,447),
  (1616989099,448),
  (1616989855,645),
  (1616989861,646),
  (1616989865,647),
  (1616990117,468)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded28 : Array (ℕ × ℕ) := #[
  (1616990121,654),
  (1616990889,661),
  (1617020305,518),
  (1617020307,519),
  (1617020311,520),
  (1617020317,521),
  (1617020319,522),
  (1617020325,523),
  (1617020329,524),
  (1617020331,525),
  (1617020561,535),
  (1617020563,342),
  (1617020567,536),
  (1617020573,686),
  (1617020575,687),
  (1617020581,688),
  (1617020585,689),
  (1617020587,690),
  (1617021075,550),
  (1617021079,551),
  (1617021085,697),
  (1617021087,553),
  (1617021093,698),
  (1617021097,699),
  (1617021099,700),
  (1617021335,561),
  (1617021341,562),
  (1617021343,706),
  (1617021349,707),
  (1617021353,708),
  (1617021853,570),
  (1617021855,714)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded29 : Array (ℕ × ℕ) := #[
  (1617021861,572),
  (1617021865,715),
  (1617022623,722),
  (1617022629,723),
  (1617022633,724),
  (1617022885,730),
  (1617022889,731),
  (1617086097,589),
  (1617086099,750),
  (1617086103,751),
  (1617086109,592),
  (1617086111,752),
  (1617086117,753),
  (1617086121,754),
  (1617086611,597),
  (1617086615,758),
  (1617086621,599),
  (1617086623,759),
  (1617086629,760),
  (1617086633,761),
  (1617086871,763),
  (1617086877,603),
  (1617086879,764),
  (1617086885,605),
  (1617086889,765),
  (1617087389,606),
  (1617087391,767),
  (1617087397,768),
  (1617088159,770),
  (1617088165,796),
  (1617088421,772),
  (1617119379,773)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded30 : Array (ℕ × ℕ) := #[
  (1617119383,774),
  (1617119389,775),
  (1617119391,776),
  (1617119397,777),
  (1617119401,799),
  (1617119639,779),
  (1617119645,780),
  (1617119647,781),
  (1617119653,782),
  (1617119657,801),
  (1617120157,783),
  (1617120159,784),
  (1617120165,785),
  (1617120927,786),
  (1617120933,802),
  (1617121189,803),
  (1617185175,617),
  (1617185181,787),
  (1617185183,788),
  (1617185189,804),
  (1617185693,789),
  (1617185695,790),
  (1617186463,805),
  (1617218461,791),
  (1617218463,806),
  (1885423269,619),
  (1885423273,620),
  (1885423767,415),
  (1885423773,416),
  (1885423775,417),
  (1885423781,629),
  (1885424023,430)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded31 : Array (ℕ × ℕ) := #[
  (1885424029,431),
  (1885424031,432),
  (1885424037,433),
  (1885424541,444),
  (1885424543,445),
  (1885424549,446),
  (1885425311,645),
  (1885425317,646),
  (1885425573,468),
  (1885455761,518),
  (1885455763,519),
  (1885455767,520),
  (1885455773,521),
  (1885455775,522),
  (1885455781,523),
  (1885455785,524),
  (1885456017,535),
  (1885456019,342),
  (1885456023,536),
  (1885456029,686),
  (1885456031,687),
  (1885456037,688),
  (1885456531,550),
  (1885456535,551),
  (1885456541,697),
  (1885456543,553),
  (1885456549,698),
  (1885456791,561),
  (1885456797,562),
  (1885456799,706),
  (1885456805,707),
  (1885457309,570)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded32 : Array (ℕ × ℕ) := #[
  (1885457311,714),
  (1885457317,572),
  (1885458079,722),
  (1885521553,589),
  (1885521555,750),
  (1885521559,751),
  (1885521565,592),
  (1885521567,752),
  (1885521573,753),
  (1885522067,597),
  (1885522071,758),
  (1885522077,599),
  (1885522079,759),
  (1885522327,763),
  (1885522333,603),
  (1885522335,764),
  (1885522845,606),
  (1885522847,767),
  (1885523615,770),
  (1885554835,773),
  (1885554839,774),
  (1885554845,775),
  (1885554847,776),
  (1885555095,779),
  (1885555101,780),
  (1885555103,781),
  (1885555613,783),
  (1885555615,784),
  (1885620631,617),
  (1885620637,787),
  (1885620639,788),
  (1885621149,789)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded33 : Array (ℕ × ℕ) := #[
  (1885653917,791),
  (2153859223,415),
  (2153859229,416),
  (2153859231,417),
  (2153859479,430),
  (2153859485,431),
  (2153859487,432),
  (2153859997,444),
  (2153859999,445),
  (2153891217,518),
  (2153891219,519),
  (2153891223,520),
  (2153891229,521),
  (2153891231,522),
  (2153891473,535),
  (2153891475,342),
  (2153891479,536),
  (2153891485,686),
  (2153891487,687),
  (2153891987,550),
  (2153891991,551),
  (2153891997,697),
  (2153891999,553),
  (2153892247,561),
  (2153892253,562),
  (2153892765,570),
  (2153957009,589),
  (2153957011,750),
  (2153957015,751),
  (2153957021,592),
  (2153957523,597),
  (2153957527,758)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded34 : Array (ℕ × ℕ) := #[
  (2153957533,599),
  (2153957783,763),
  (2153957789,603),
  (2153958301,606),
  (2153990291,773),
  (2153990295,774),
  (2153990301,775),
  (2153990551,779),
  (2153990557,780),
  (2154056087,617),
  (2422294679,415),
  (2422294685,416),
  (2422294935,430),
  (2422294941,431),
  (2422326673,518),
  (2422326675,519),
  (2422326679,520),
  (2422326685,521),
  (2422326929,535),
  (2422326931,342),
  (2422326935,536),
  (2422326941,686),
  (2422327443,550),
  (2422327447,551),
  (2422327703,561),
  (2422392465,589),
  (2422392467,750),
  (2422392471,751),
  (2422392979,597),
  (2422392983,758),
  (2422393239,763),
  (2422425747,773)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded35 : Array (ℕ × ℕ) := #[
  (2422425751,774),
  (2422426007,779),
  (2690730135,415),
  (2690762129,518),
  (2690762131,519),
  (2690762135,520),
  (2690762385,535),
  (2690762387,342),
  (2690762899,550),
  (2690827921,589),
  (2690827923,750),
  (2690828435,597),
  (2690861203,773),
  (2959197585,518),
  (2959197587,519),
  (2959197841,535),
  (2959263377,589),
  (3227633041,518),
  (3227633297,535),
  (35175654345,15),
  (35175654351,16),
  (35175654355,17),
  (35175654361,18),
  (35175654369,19),
  (35175654373,20),
  (35175654375,21),
  (35175654379,22),
  (35175654381,23),
  (35175654385,24),
  (35175654607,25),
  (35175654611,26),
  (35175654617,27)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded36 : Array (ℕ × ℕ) := #[
  (35175654625,28),
  (35175654629,29),
  (35175654631,30),
  (35175654635,31),
  (35175654637,32),
  (35175654641,33),
  (35175655379,34),
  (35175655385,35),
  (35175655393,36),
  (35175655397,37),
  (35175655399,38),
  (35175655403,39),
  (35175655405,40),
  (35175655897,41),
  (35175655905,42),
  (35175655909,43),
  (35175655911,44),
  (35175655915,45),
  (35175655917,46),
  (35175656673,47),
  (35175656677,48),
  (35175656679,49),
  (35175656683,50),
  (35175656685,51),
  (35175657701,52),
  (35175657703,53),
  (35175657707,54),
  (35175657709,55),
  (35175658215,56),
  (35175658219,57),
  (35175658221,58),
  (35175658475,59)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded37 : Array (ℕ × ℕ) := #[
  (35175658477,60),
  (35175658989,61),
  (35175716789,71),
  (35175716795,72),
  (35175716797,73),
  (35175716803,74),
  (35175716807,75),
  (35175716809,76),
  (35175716815,77),
  (35175716819,78),
  (35175716825,79),
  (35175716833,80),
  (35175716837,81),
  (35175716839,82),
  (35175717563,83),
  (35175717565,84),
  (35175717571,85),
  (35175717575,86),
  (35175717577,87),
  (35175717583,88),
  (35175717587,89),
  (35175717593,90),
  (35175717601,91),
  (35175717605,92),
  (35175718333,93),
  (35175718339,94),
  (35175718343,95),
  (35175718345,96),
  (35175718351,97),
  (35175718355,98),
  (35175718361,99),
  (35175718369,100)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded38 : Array (ℕ × ℕ) := #[
  (35175718373,101),
  (35175718595,102),
  (35175718599,103),
  (35175718601,104),
  (35175718607,105),
  (35175718611,106),
  (35175718617,107),
  (35175718625,108),
  (35175719367,109),
  (35175719369,110),
  (35175719375,111),
  (35175719379,112),
  (35175719385,113),
  (35175719393,114),
  (35175719881,115),
  (35175719887,116),
  (35175719891,117),
  (35175719897,118),
  (35175719905,119),
  (35175720143,120),
  (35175720147,121),
  (35175720153,122),
  (35175720915,123),
  (35175720921,124),
  (35175721433,125),
  (35175749039,133),
  (35175749045,134),
  (35175749051,135),
  (35175749053,136),
  (35175749059,137),
  (35175749063,138),
  (35175749065,139)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded39 : Array (ℕ × ℕ) := #[
  (35175749071,140),
  (35175749075,141),
  (35175749557,142),
  (35175749563,143),
  (35175749565,144),
  (35175749571,145),
  (35175749575,146),
  (35175749577,147),
  (35175749583,148),
  (35175749587,149),
  (35175750331,150),
  (35175750333,151),
  (35175750339,152),
  (35175750343,153),
  (35175750345,154),
  (35175750351,155),
  (35175751101,156),
  (35175751107,157),
  (35175751111,158),
  (35175751113,159),
  (35175751363,160),
  (35175751367,161),
  (35175751369,162),
  (35175752135,163),
  (35175752137,164),
  (35175752649,165),
  (35175811479,166),
  (35175811485,167),
  (35175811487,168),
  (35175811493,169),
  (35175811497,170),
  (35175811499,171)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded40 : Array (ℕ × ℕ) := #[
  (35175811503,172),
  (35175811509,173),
  (35175811515,174),
  (35175811517,175),
  (35175811523,176),
  (35175811527,177),
  (35175811529,178),
  (35175811535,179),
  (35175811539,180),
  (35175811545,181),
  (35175811553,182),
  (35175811557,183),
  (35175812767,185),
  (35175812773,186),
  (35175812777,187),
  (35175812779,188),
  (35175812783,189),
  (35175812789,190),
  (35175812795,191),
  (35175812797,192),
  (35175812803,193),
  (35175812807,194),
  (35175812809,195),
  (35175813029,196),
  (35175813033,197),
  (35175813035,198),
  (35175813039,199),
  (35175813045,200),
  (35175813051,201),
  (35175813053,202),
  (35175813059,203),
  (35175813063,204)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded41 : Array (ℕ × ℕ) := #[
  (35175813065,205),
  (35175813801,206),
  (35175813803,207),
  (35175813807,208),
  (35175813813,209),
  (35175813819,210),
  (35175813821,211),
  (35175813827,212),
  (35175814315,213),
  (35175814319,214),
  (35175814325,215),
  (35175814331,216),
  (35175814333,217),
  (35175814339,218),
  (35175814575,219),
  (35175814581,220),
  (35175814587,221),
  (35175814589,222),
  (35175814595,223),
  (35175815093,224),
  (35175815099,225),
  (35175815101,226),
  (35175815867,227),
  (35175815869,228),
  (35175816637,229),
  (35175844765,230),
  (35175844767,231),
  (35175844773,232),
  (35175844777,233),
  (35175844779,234),
  (35175844783,235),
  (35175844789,236)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded42 : Array (ℕ × ℕ) := #[
  (35175844795,237),
  (35175844797,238),
  (35175844803,239),
  (35175844807,240),
  (35175844809,241),
  (35175844815,242),
  (35175845535,243),
  (35175845541,244),
  (35175845545,245),
  (35175845547,246),
  (35175845551,247),
  (35175845557,248),
  (35175845563,249),
  (35175845565,250),
  (35175845571,251),
  (35175845575,252),
  (35175845797,253),
  (35175845801,254),
  (35175845803,255),
  (35175845807,256),
  (35175845813,257),
  (35175845819,258),
  (35175845821,259),
  (35175845827,260),
  (35175846569,261),
  (35175846571,262),
  (35175846575,263),
  (35175846581,264),
  (35175846587,265),
  (35175846589,266),
  (35175847083,267),
  (35175847087,268)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded43 : Array (ℕ × ℕ) := #[
  (35175847093,269),
  (35175847099,270),
  (35175847101,271),
  (35175847343,272),
  (35175847349,273),
  (35175847355,274),
  (35175847357,275),
  (35175847861,276),
  (35175847867,277),
  (35175848635,278),
  (35175911071,279),
  (35175911077,280),
  (35175911081,281),
  (35175911083,282),
  (35175911087,283),
  (35175911093,284),
  (35175911099,285),
  (35175911101,286),
  (35175911333,287),
  (35175911337,288),
  (35175911339,289),
  (35175911343,290),
  (35175911349,291),
  (35175911355,292),
  (35175911357,293),
  (35175912105,294),
  (35175912107,295),
  (35175912111,296),
  (35175912117,297),
  (35175912123,298),
  (35175912619,299),
  (35175912623,300)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded44 : Array (ℕ × ℕ) := #[
  (35175912629,301),
  (35175912879,302),
  (35175912885,303),
  (35175913397,304),
  (35176009637,305),
  (35176009641,306),
  (35176009643,307),
  (35176009647,308),
  (35176009653,309),
  (35176010409,310),
  (35176010411,311),
  (35176010415,312),
  (35176010923,314),
  (35176043177,318),
  (35176043179,319),
  (35179908767,333),
  (35179908773,334),
  (35179908777,335),
  (35179908779,336),
  (35179908783,337),
  (35179910315,340),
  (35179941797,345),
  (35179941801,346),
  (35179941803,347),
  (35179942569,348),
  (35180005783,349),
  (35180005789,350),
  (35180005791,351),
  (35180005797,352),
  (35180005801,353),
  (35180005803,354),
  (35180006301,355)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded45 : Array (ℕ × ℕ) := #[
  (35180006303,356),
  (35180006309,357),
  (35180006313,358),
  (35180007071,359),
  (35180007077,360),
  (35180007333,361),
  (35180039069,362),
  (35180039071,363),
  (35180039077,364),
  (35180039839,365),
  (35180039845,366),
  (35180040101,367),
  (35180105375,368),
  (35188328595,369),
  (35188328599,370),
  (35188328605,371),
  (35188328607,372),
  (35188328855,373),
  (35188328861,374),
  (35188328863,375),
  (35188329373,376),
  (35188394391,377),
  (35188394397,378),
  (35192588695,379),
  (69560749727,618),
  (4502529333947,313),
  (4502529398709,315),
  (4502529398715,316),
  (4502529431477,317),
  (4502533527477,320),
  (4502533527483,321),
  (4502533592495,322)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def coded46 : Array (ℕ × ℕ) := #[
  (4502533592501,323),
  (4502533592507,324),
  (4502533593013,325),
  (4502533625781,326),
  (4502546175407,327),
  (4502546175413,328)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def codedAt (idx : ℕ) : ℕ × ℕ :=
  match idx / 32 with
  | 0 => coded0[idx%32]!
  | 1 => coded1[idx%32]!
  | 2 => coded2[idx%32]!
  | 3 => coded3[idx%32]!
  | 4 => coded4[idx%32]!
  | 5 => coded5[idx%32]!
  | 6 => coded6[idx%32]!
  | 7 => coded7[idx%32]!
  | 8 => coded8[idx%32]!
  | 9 => coded9[idx%32]!
  | 10 => coded10[idx%32]!
  | 11 => coded11[idx%32]!
  | 12 => coded12[idx%32]!
  | 13 => coded13[idx%32]!
  | 14 => coded14[idx%32]!
  | 15 => coded15[idx%32]!
  | 16 => coded16[idx%32]!
  | 17 => coded17[idx%32]!
  | 18 => coded18[idx%32]!
  | 19 => coded19[idx%32]!
  | 20 => coded20[idx%32]!
  | 21 => coded21[idx%32]!
  | 22 => coded22[idx%32]!
  | 23 => coded23[idx%32]!
  | 24 => coded24[idx%32]!
  | 25 => coded25[idx%32]!
  | 26 => coded26[idx%32]!
  | 27 => coded27[idx%32]!
  | 28 => coded28[idx%32]!
  | 29 => coded29[idx%32]!
  | 30 => coded30[idx%32]!
  | 31 => coded31[idx%32]!
  | 32 => coded32[idx%32]!
  | 33 => coded33[idx%32]!
  | 34 => coded34[idx%32]!
  | 35 => coded35[idx%32]!
  | 36 => coded36[idx%32]!
  | 37 => coded37[idx%32]!
  | 38 => coded38[idx%32]!
  | 39 => coded39[idx%32]!
  | 40 => coded40[idx%32]!
  | 41 => coded41[idx%32]!
  | 42 => coded42[idx%32]!
  | 43 => coded43[idx%32]!
  | 44 => coded44[idx%32]!
  | 45 => coded45[idx%32]!
  | 46 => coded46[idx%32]!
  | _ => (0,808)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def findCode (code : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 808
  | fuel+1, low, high =>
    if high ≤ low then 808 else
      let mid := (low+high)/2
      let row := codedAt mid
      if code < row.1 then findCode code fuel low mid
      else if row.1 < code then findCode code fuel (mid+1) high
      else row.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private def seedIndex (a : ℕ) (ps : List ℕ) : ℕ :=
  if a = 0 ∨ 12 < a ∨ ps.any (fun p => 127 < p) then 808 else
    findCode (ps.foldl (fun k p => 128*k+p) a) 12 0 1478

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def initialSeed? (fs : List (ℕ × ℕ)) : Option ℕ :=
  let i := seedIndex (fs.headD (0,0)).2 (fs.map Prod.fst)
  if i = 808 then none else
    match indexedRow? i with
    | none => none
    | some r => applyRow? r fs


end OMA.WeirdTwelve

namespace OMA.WeirdTwelve.SeedBank
open SeedKernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows0 : List Row := LookupBank.rows0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked0 : rows0.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows1 : List Row := LookupBank.rows1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked1 : rows1.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows2 : List Row := LookupBank.rows2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked2 : rows2.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows3 : List Row := LookupBank.rows3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked3 : rows3.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows4 : List Row := LookupBank.rows4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked4 : rows4.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows5 : List Row := LookupBank.rows5
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked5 : rows5.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows6 : List Row := LookupBank.rows6
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked6 : rows6.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows7 : List Row := LookupBank.rows7
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked7 : rows7.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows8 : List Row := LookupBank.rows8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked8 : rows8.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows9 : List Row := LookupBank.rows9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked9 : rows9.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows10 : List Row := LookupBank.rows10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked10 : rows10.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows11 : List Row := LookupBank.rows11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked11 : rows11.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows12 : List Row := LookupBank.rows12
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked12 : rows12.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows13 : List Row := LookupBank.rows13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked13 : rows13.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows14 : List Row := LookupBank.rows14
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked14 : rows14.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows15 : List Row := LookupBank.rows15
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked15 : rows15.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows16 : List Row := LookupBank.rows16
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked16 : rows16.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows17 : List Row := LookupBank.rows17
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked17 : rows17.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows18 : List Row := LookupBank.rows18
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked18 : rows18.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows19 : List Row := LookupBank.rows19
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked19 : rows19.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows20 : List Row := LookupBank.rows20
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked20 : rows20.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows21 : List Row := LookupBank.rows21
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked21 : rows21.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows22 : List Row := LookupBank.rows22
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked22 : rows22.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows23 : List Row := LookupBank.rows23
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked23 : rows23.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows24 : List Row := LookupBank.rows24
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked24 : rows24.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows25 : List Row := LookupBank.rows25
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked25 : rows25.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows26 : List Row := LookupBank.rows26
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked26 : rows26.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows27 : List Row := LookupBank.rows27
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked27 : rows27.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows28 : List Row := LookupBank.rows28
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked28 : rows28.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows29 : List Row := LookupBank.rows29
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked29 : rows29.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows30 : List Row := LookupBank.rows30
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked30 : rows30.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows31 : List Row := LookupBank.rows31
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked31 : rows31.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows32 : List Row := LookupBank.rows32
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked32 : rows32.all rowOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
abbrev rows33 : List Row := LookupBank.rows33
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem checked33 : rows33.all rowOK = true := by decide +kernel


end OMA.WeirdTwelve.SeedBank

namespace OMA.WeirdTwelve
open OMA.WeirdSeven SeedKernel

set_option maxRecDepth 100000 in
private theorem rowBlock_checked (i : ℕ) : (rowBlock i).all rowOK = true := by
  unfold rowBlock
  split
  · exact SeedBank.checked0
  · exact SeedBank.checked1
  · exact SeedBank.checked2
  · exact SeedBank.checked3
  · exact SeedBank.checked4
  · exact SeedBank.checked5
  · exact SeedBank.checked6
  · exact SeedBank.checked7
  · exact SeedBank.checked8
  · exact SeedBank.checked9
  · exact SeedBank.checked10
  · exact SeedBank.checked11
  · exact SeedBank.checked12
  · exact SeedBank.checked13
  · exact SeedBank.checked14
  · exact SeedBank.checked15
  · exact SeedBank.checked16
  · exact SeedBank.checked17
  · exact SeedBank.checked18
  · exact SeedBank.checked19
  · exact SeedBank.checked20
  · exact SeedBank.checked21
  · exact SeedBank.checked22
  · exact SeedBank.checked23
  · exact SeedBank.checked24
  · exact SeedBank.checked25
  · exact SeedBank.checked26
  · exact SeedBank.checked27
  · exact SeedBank.checked28
  · exact SeedBank.checked29
  · exact SeedBank.checked30
  · exact SeedBank.checked31
  · exact SeedBank.checked32
  · exact SeedBank.checked33
  · rfl

set_option maxRecDepth 100000 in
private theorem indexedRow_sound {i : ℕ} {r : Row} (get : indexedRow? i = some r) : rowOK r = true :=
  List.all_eq_true.mp (rowBlock_checked (i/24)) r (List.mem_iff_getElem?.mpr ⟨i%24,get⟩)

set_option maxRecDepth 100000 in
theorem initialSeed?_sound {fs : List (ℕ × ℕ)} {L : ℕ}
    (found : initialSeed? fs = some L) : GrowCover (factValue fs) L := by
  unfold initialSeed? at found
  dsimp only at found
  split at found
  next => contradiction
  next =>
    split at found
    next => contradiction
    next r get =>
      exact applyRow_sound (indexedRow_sound get) found

set_option maxRecDepth 100000 in
theorem initialSeed_sound {fs : List (ℕ × ℕ)} {L : ℕ}
    (_hv : factValid fs = true) (_he : ∀ z ∈ fs, 1 ≤ z.2) (found : initialSeed? fs = some L) :
    GrowCover (factValue fs) L := initialSeed?_sound found

end OMA.WeirdTwelve

namespace OMA.WeirdSeven

private theorem scaledMiddle {L H t z : ℕ} (hstep : t ≤ H - L + 1) (hLH : L ≤ H)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hzl : L + t * lo ≤ z) (hzh : z ≤ H + t * hi) :
    ∃ j, lo ≤ j ∧ j ≤ hi ∧ L + t * j ≤ z ∧ z ≤ H + t * j := by
  induction hi with
  | zero =>
    exact ⟨lo, le_rfl, hlo, hzl, by simpa [show lo = 0 by omega] using hzh⟩
  | succ k ih =>
    by_cases h : z ≤ H + t * k ∧ lo ≤ k
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih h.2 h.1
      exact ⟨j, h1, by omega, h3, h4⟩
    · refine ⟨k+1, hlo, le_rfl, ?_, hzh⟩
      by_cases heq : lo = k+1
      · simpa [← heq] using hzl
      · rw [Nat.mul_succ]
        omega

theorem scaledIndex {L A S t z : ℕ}
    (hL : 1 ≤ L) (hA : 2*L ≤ A) (hSL : 2*L ≤ S) (gap : t*L ≤ A-2*L+1)
    (hzl : L ≤ z) (hzh : z ≤ A + t*S - L) :
    ∃ j, (j = 0 ∨ (L ≤ j ∧ j ≤ S-L) ∨ j = S) ∧ L + t*j ≤ z ∧ z ≤ A-L + t*j := by
  by_cases low : z ≤ A-L
  · exact ⟨0, Or.inl rfl, by simpa using hzl, by simpa using low⟩
  by_cases high : L + t*S ≤ z
  · exact ⟨S, Or.inr (Or.inr rfl), high, by omega⟩
  have ht : t ≤ t*L := by simpa using Nat.mul_le_mul_left t hL
  have split : t*S = t*(S-L) + t*L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨j, hlo, hhi, h1, h2⟩ := scaledMiddle (L := L) (H := A-L) (t := t) (z := z)
    (by omega) (by omega) L (S-L) (by omega) (by omega) (by omega)
  exact ⟨j, Or.inr (Or.inl ⟨hlo, hhi⟩), h1, h2⟩

theorem Cover.scaledChoice {D : Finset ℕ} {L S t j : ℕ} (h : Cover D L (S-L))
    (hS : D.sum id = S) (hj : j = 0 ∨ (L ≤ j ∧ j ≤ S-L) ∨ j = S) :
    ∃ U ⊆ D.image (t * ·), U.sum id = t*j := by
  by_cases ht : t = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [ht]⟩
  obtain ⟨T, hT, hv⟩ : ∃ T ⊆ D, T.sum id = j := by
    rcases hj with rfl | ⟨hlo, hhi⟩ | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact h j hlo hhi
    · exact ⟨D, le_rfl, hS⟩
  refine ⟨T.image (t * ·), Finset.image_mono _ hT, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) heq)]
  simp only [id_eq]
  simpa [Finset.mul_sum] using congrArg (t * ·) hv

theorem Cover.addScaled {C D : Finset ℕ} {L A S t : ℕ}
    (hC : Cover C L (A-L)) (hD : Cover D L (S-L)) (hS : D.sum id = S)
    (hd : Disjoint C (D.image (t * ·))) (hL : 1 ≤ L) (hA : 2*L ≤ A)
    (hSL : 2*L ≤ S) (gap : t*L ≤ A-2*L+1) :
    Cover (C ∪ D.image (t * ·)) L (A+t*S-L) := by
  intro z hzl hzh
  obtain ⟨j, hj, h1, h2⟩ := scaledIndex hL hA hSL gap hzl hzh
  obtain ⟨T, hT, hv⟩ := hC (z - t*j) (by omega) (by omega)
  obtain ⟨U, hU, hu⟩ := hD.scaledChoice (t := t) hS hj
  exact ⟨T ∪ U, Finset.union_subset_union hT hU, by
    rw [Finset.sum_union (hd.mono hT hU), hv, hu]
    omega⟩

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

/-- The sum of the first r powers, omitting p^r. -/
def blockPowSum (p r : ℕ) := ∑ i ∈ Finset.range r, p^i

private theorem blockPowSum_succ (p r : ℕ) :
    blockPowSum p (r+1) = blockPowSum p r + p^r := Finset.sum_range_succ ..

private theorem blockPowSum_pos (p r : ℕ) : 0 < blockPowSum p (r+1) := by
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ Finset.range (r+1) by simp)
  exact Nat.succ_le_iff.mp (by simpa [blockPowSum] using h)

/-- All proper divisors of k in the layers from 0 to r. -/
def primeBlocks (k p r : ℕ) :=
  (Finset.range (r+1)).biUnion (fun i => k.properDivisors.image (p^i * ·))

/-- Add the full divisor k in the first j layers. -/
def withBlockTops (k p e j : ℕ) :=
  primeBlocks k p e ∪ (Finset.range j).image (fun i => p^i*k)

private theorem memPrimeBlocks {k p r x : ℕ} : x ∈ primeBlocks k p r ↔
    ∃ i ≤ r, ∃ d ∈ k.properDivisors, p^i * d = x := by
  simp only [primeBlocks, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image]

private theorem blockValuation {p k d : ℕ} (hp : p.Prime) (hc : p.Coprime k)
    (hk : 0 < k) (hd : d ∣ k) (i : ℕ) : (p^i * d).factorization p = i := by
  have hnd : ¬p ∣ d := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hd hk).ne',
    Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hnd,
    Nat.add_zero]

theorem primeBlocks_disjoint_next {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (r : ℕ) :
    Disjoint (primeBlocks k p r) (k.properDivisors.image (p^(r+1) * ·)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,d,hd,rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hy
  have h := congrArg (fun n : ℕ => n.factorization p) heq
  simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hv).1,
    blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1] at h
  omega

theorem blockTop_fresh {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (e j : ℕ) : p^j * k ∉ withBlockTops k p e j := by
  intro hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i,hi,d,hd,heq⟩ := memPrimeBlocks.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1,
      blockValuation hp hc hk dvd_rfl] at v
    subst i
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) heq
    have := (Nat.mem_properDivisors.mp hd).2
    omega
  · obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk dvd_rfl] at v
    exact (Finset.mem_range.mp hi).ne v

theorem primeBlocks_subset_proper {k p e : ℕ} (hp : p.Prime) :
    primeBlocks k p e ⊆ (k*p^e).properDivisors := by
  intro x hx
  obtain ⟨i,hi,d,hd,rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨hdk,hlt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm k]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p hi) hdk,
    (Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos i)).trans_le
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_right hp.pos hi))⟩

theorem withBlockTops_subset_proper {k p e : ℕ} (hp : p.Prime) (hk : 0 < k) :
    withBlockTops k p e e ⊆ (k*p^e).properDivisors := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact primeBlocks_subset_proper hp h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have h := Finset.mem_range.mp hi
    rw [mul_comm k]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p h.le) dvd_rfl,
      Nat.mul_lt_mul_of_pos_right ((pow_right_strictMono₀ hp.one_lt) h) hk⟩


private theorem primeBlocksCover {p k S L e : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hL : 1 ≤ L) (hS : 2*L ≤ S) (hsum : k.properDivisors.sum id = S)
    (hbase : Cover k.properDivisors L (S-L))
    (hgap : ∀ i < e, p^(i+1)*L ≤ S*blockPowSum p (i+1) - 2*L + 1) :
    Cover (primeBlocks k p e) L (S*blockPowSum p (e+1)-L) := by
  induction e with
  | zero => simpa [primeBlocks, blockPowSum] using hbase
  | succ e ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have ha : S ≤ S * blockPowSum p (e+1) := Nat.le_mul_of_pos_right S (blockPowSum_pos p e)
    have hnew := hold.addScaled hbase hsum (primeBlocks_disjoint_next hp hk hc e) hL
      (hS.trans ha) hS (hgap e (by omega))
    rw [primeBlocks, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    change Cover (primeBlocks k p e ∪ _) L _
    rw [blockPowSum_succ p (e+1), Nat.mul_add, Nat.mul_comm S (p^(e+1))]
    exact hnew

private theorem blockTopCover {p k S L e j : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hS : 2*L ≤ S)
    (hbase : Cover (primeBlocks k p e) L (S*blockPowSum p (e+1)-L))
    (hgap : ∀ i < j, k*p^i ≤ S*blockPowSum p (e+1) + k*blockPowSum p i - 2*L + 1) :
    Cover (withBlockTops k p e j) L
      (S*blockPowSum p (e+1) + k*blockPowSum p j - L) := by
  induction j with
  | zero => simpa [withBlockTops, blockPowSum] using hbase
  | succ j ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have hA : 2*L ≤ S*blockPowSum p (e+1) :=
      hS.trans (Nat.le_mul_of_pos_right S (blockPowSum_pos p e))
    have hg := hgap j (by omega)
    rw [mul_comm k (p^j)] at hg
    have hnew := hold.extend (blockTop_fresh hp hk hc e j) (by omega) (by omega)
    rw [withBlockTops, Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    change Cover (insert _ (withBlockTops k p e j)) L _
    rw [blockPowSum_succ p j, Nat.mul_add, Nat.mul_comm k (p^j)]
    convert hnew using 1
    omega

/-- Extend a middle interval of subset sums from the proper divisors of k to
those of k*p^e. The two gap hypotheses correspond to adding all scaled
copies of the original proper divisors and then the missing copies of k. -/
theorem coverPrimePowerBlocks {k p e L S : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (hsigma : sigma 1 k = S+k) (hL : 1 ≤ L)
    (hS : 2*L ≤ S) (hbase : Cover k.properDivisors L (S-L))
    (hblocks : ∀ i < e, p^(i+1)*L ≤ S*blockPowSum p (i+1) - 2*L + 1)
    (htops : ∀ j < e, k*p^j ≤ S*blockPowSum p (e+1) + k*blockPowSum p j - 2*L + 1) :
    Cover (k*p^e).properDivisors L (sigma 1 (k*p^e)-k*p^e-L) := by
  have hsum : k.properDivisors.sum id = S := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsigma
    exact Nat.add_right_cancel hsigma
  have h := primeBlocksCover hp hk hc hL hS hsum hbase hblocks
  have result := (blockTopCover hp hk hc hS h htops).mono (withBlockTops_subset_proper hp hk)
  have heq : sigma 1 (k*p^e) =
      S*blockPowSum p (e+1) + k*blockPowSum p e + k*p^e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right e),
      sigma_one_apply_prime_pow hp, hsigma]
    change (S+k) * blockPowSum p (e+1) = _
    rw [blockPowSum_succ]
    ring
  rw [heq, Nat.add_sub_cancel]
  exact result

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

private theorem powerLeBlock {p i r : ℕ} (hi : i < r) : p^i ≤ blockPowSum p r := by
  exact Finset.single_le_sum (f := fun j => p^j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)

private theorem scaleSlack {A B L t : ℕ} (hL : 1 ≤ L) (h : A+2*L ≤ B+1)
    (ht : 0<t) : t*A+2*L ≤ t*B+1 := by
  have slack : 2*L - 1 + 1 = 2*L := by omega
  have a : A+(2*L-1) ≤ B := by omega
  have m := Nat.mul_le_mul_left t a
  have w := Nat.le_mul_of_pos_left (2*L-1) ht
  rw [Nat.mul_add] at m
  omega

theorem coverPrimePowerScalar {k p e L S : ℕ} (hp : p.Prime) (hk : 0<k)
    (hc : p.Coprime k) (hs : sigma 1 k = S+k) (hL : 1≤L) (hS : 2*L≤S)
    (base : Cover k.properDivisors L (S-L))
    (small : p*L+2*L ≤ S+1) (large : k+2*L ≤ p*S+1) :
    Cover (k*p^e).properDivisors L (sigma 1 (k*p^e)-k*p^e-L) := by
  apply coverPrimePowerBlocks hp hk hc hs hL hS base
  · intro i hi
    have h := scaleSlack hL small (pow_pos hp.pos i)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p:=p) (Nat.lt_succ_self i))
    rw [pow_succ]
    rw [← Nat.mul_assoc] at h
    rw [Nat.mul_comm S (p^i)] at le
    change p^i*S ≤ S*blockPowSum p (i+1) at le
    omega
  · intro j hj
    have h := scaleSlack hL large (pow_pos hp.pos j)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p:=p) (show j+1 < e+1 by omega))
    rw [pow_succ, Nat.mul_comm S (_*_), Nat.mul_assoc] at le
    rw [Nat.mul_comm (p^j) k] at h
    omega

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

theorem primePowerMap_value (ps : List ℕ) (e : ℕ → ℕ) :
    factValue (ps.map fun p => (p, e p)) = (ps.map fun p => p ^ e p).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [factValue, ih]

theorem primePowerMap_coprime {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (ps : List ℕ)
    (hprime : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    p.Coprime (factValue (ps.map fun q => (q, e q))) := by
  induction ps with
  | nil => simp [factValue]
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hq := hprime q (by simp)
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨((Nat.coprime_primes hp hq).mpr hnot.1).pow_right _, ih
      (fun r hr => hprime r (List.mem_cons_of_mem _ hr)) hnot.2⟩

theorem primePowerMap_valid (ps : List ℕ) (e : ℕ → ℕ) (hd : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) : factValid (ps.map fun p => (p, e p)) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hd⟩
    have hp := hprime p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, factValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp, primePowerMap_coprime hp e ps ht hnot⟩, ih hd ht⟩

theorem factors_of_primeFactorsList {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (hd : ps.Nodup)
    (hs : ps.toFinset = n.primeFactors) :
    let fs := ps.map fun p => (p, n.factorization p)
    factValue fs = n ∧ factValid fs = true ∧ ∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2 := by
  dsimp only
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors :=
    hs ▸ List.mem_toFinset.mpr hp
  refine ⟨?_, primePowerMap_valid ps n.factorization hd
    (fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp)), ?_⟩
  · rw [primePowerMap_value, ← List.prod_toFinset _ hd, hs]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro pe hpe
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpe
    have hprime := Nat.prime_of_mem_primeFactors (hmem p hp)
    exact ⟨hprime, hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hmem p hp))⟩

theorem factValue_append_factors (xs ys : List (ℕ × ℕ)) :
    factValue (xs ++ ys) = factValue xs * factValue ys := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih => rcases a with ⟨p,e⟩; simp [factValue, ih, mul_assoc]

theorem factValid_append_split {xs ys : List (ℕ × ℕ)} (h : factValid (xs ++ ys) = true) :
    factValid xs = true ∧ factValid ys = true ∧ (factValue xs).Coprime (factValue ys) := by
  induction xs with
  | nil => simpa [factValid, factValue] using h
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [List.cons_append, factValid, Bool.and_eq_true, decide_eq_true_eq,
      factValue_append_factors, Nat.coprime_mul_iff_right] at h
    obtain ⟨hx,hy,hxy⟩ := ih h.2
    exact ⟨by simpa only [factValid, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro h.1.1 h.1.2.1) hx, hy,
      Nat.coprime_mul_iff_left.mpr ⟨h.1.2.2.pow_left e, hxy⟩⟩

theorem factValue_pos_of_valid {xs : List (ℕ × ℕ)} (hv : factValid xs = true) :
    0 < factValue xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.mul_pos (pow_pos hv.1.1.pos _) (ih hv.2)

theorem factValue_one_lt_of_nonempty {xs : List (ℕ × ℕ)} (hv : factValid xs = true)
    (hexp : ∀ pe ∈ xs, 0 < pe.2) (hne : xs ≠ []) : 1 < factValue xs := by
  obtain ⟨⟨p,e⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have he := hexp (p,e) (by simp)
  have hpow : 1 < p ^ e := one_lt_pow₀ hv.1.1.one_lt (Nat.ne_of_gt he)
  exact hpow.trans_le (Nat.le_mul_of_pos_right _ (factValue_pos_of_valid hv.2))

theorem prefixSigmaLt {pre tail : List (ℕ × ℕ)} {n : ℕ}
    (hval : factValue (pre ++ tail) = n) (hv : factValid (pre ++ tail) = true)
    (hexp : ∀ pe ∈ tail, 0 < pe.2) (ht : tail ≠ [])
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) :
    factSigma pre < 2 * factValue pre := by
  obtain ⟨hpre, htail, _⟩ := factValid_append_split hv
  have hp := factValue_pos_of_valid hpre
  have hgt := factValue_one_lt_of_nonempty htail hexp ht
  rw [factValue_append_factors] at hval
  have hlt : factValue pre < n := by
    rw [← hval]
    simpa using (Nat.mul_lt_mul_of_pos_left hgt hp)
  have hd := primitive _ (Nat.mem_properDivisors.mpr ⟨⟨_, hval.symm⟩, hlt⟩)
  rw [← sigmaFact pre hpre, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hd
  omega

end OMA.WeirdSeven

namespace OMA.WeirdSeven

private theorem deficitSplit {k s : ℕ} (hd : s < 2*k) (q : ℕ) :
    q*(2*k-s) + s*q = 2*k*q := by
  calc
    _ = ((2*k-s)+s)*q := by ring
    _ = _ := by rw [Nat.sub_add_cancel hd.le]

private theorem predMulAdd (x y : ℕ) (hx : 0 < x) : (x-1)*y+y = x*y := by
  calc
    _ = ((x-1)+1)*y := by ring
    _ = _ := by rw [Nat.sub_add_cancel hx]

theorem terminalRemovedLower {h u q : ℕ} (hd : u < 2*h)
    (hprev : u*(q+1) < 2*h*q) : u/(2*h-u) < q := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hs := deficitSplit hd q
  rw [Nat.mul_add, Nat.mul_one] at hprev
  omega

theorem terminalRepeatedBounds {k s q : ℕ} (hd : s < 2*k)
    (hprev : s*(q+1) < 2*k*q) (hcap : 2*k*(q-1) < s*q) :
    s < q*(2*k-s) ∧ q*(2*k-s) < s+(2*k-s) ∧ q = s/(2*k-s)+1 := by
  have hdiv := terminalRemovedLower hd hprev
  have hlo := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k-s)).mp hdiv
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hdiv
  have hscale := predMulAdd q (2*k) hq
  rw [Nat.mul_comm (q-1), Nat.mul_comm q] at hscale
  have hsplit := deficitSplit hd q
  have hhi : q*(2*k-s) < s+(2*k-s) := by omega
  have hpred := predMulAdd q (2*k-s) hq
  have hpredDiv : q-1 ≤ s/(2*k-s) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact ⟨hlo, hhi, by omega⟩

theorem terminalLinearBounds {k s q cap : ℕ} (hd : s < 2*k)
    (hab : 2*k*q < s*(q+1)) (hcap : k*q < cap) :
    q ≤ (s-1)/(2*k-s) ∧ q ≤ (cap-1)/k ∧ s*(q+1)-2*k*q = s-(2*k-s)*q := by
  have hsplit := deficitSplit hd q
  rw [Nat.mul_add, Nat.mul_one] at hab ⊢
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by omega)).mpr ?_, ?_⟩
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.mul_comm (2*k-s)]
    omega

end OMA.WeirdSeven

namespace OMA.WeirdSeven.H3

def cap : ℕ := 10^21

def scalarRange (L k s lo hi : ℕ) : Bool :=
  let S := s-k
  decide (2*L ≤ S) && decide (hi*L+2*L ≤ S+1) && decide (k+2*L ≤ lo*S+1)

def geomExec (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomExec q e*q+1

/-- Tests exponents from 2 through 9; z and g are the preceding power and sum. -/
def repeatedOK (L k s q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, z, g =>
    let n := k*(z*q)
    let y := s*(g*q+1)
    if cap ≤ n ∨ 2*k*z ≤ s*g then true
    else if 2*n < y then scalarRange L k s q q && decide (2*n+L ≤ y)
    else repeatedOK L k s q fuel (z*q) (g*q+1)

/-- Every feasible largest factor q^e, q ≥ first and 1 ≤ e ≤ 9, must satisfy
the scalar block inequalities and its abundance excess must be ≥ L. -/
def terminalOK (L k s first : ℕ) : Bool :=
  if 2*k ≤ s then true else
    let d := 2*k-s
    let hi := min ((s-1)/d) ((cap-1)/k)
    let q := s/d+1
    (decide (hi < first) || (scalarRange L k s first hi && decide (hi*d+L ≤ s))) &&
    (decide (q < first ∨ 2*k ≤ q*d ∨ cap ≤ k*q*q) ||
      repeatedOK L k s q 8 q (q+1))

/-- Side conditions on a nonempty remaining suffix of r large prime factors. -/
def excluded (k s first r : ℕ) : Bool :=
  let up := first^r
  decide (cap ≤ k*up) || decide (s*up ≤ 2*k*(first-1)^r)

/-- Every exponent with remaining factors. x,y describe the prefix including
the selected power; next is called only on a feasible deficient prefix. -/
def eachPower (k s p first r : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if cap ≤ x*first^r ∨ 2*x ≤ y then true
    else (excluded x y first r || next x y) && eachPower k s p first r next fuel zz gg

/-- 'ps' is an increasing list of the remaining possible primes. The
sentinel guard checks that all larger primes can be discarded. -/
def eachPrime (L k s r sentinel : ℕ) (next : ℕ → ℕ → ℕ → List ℕ → Bool) :
    List ℕ → Bool
  | [] => excluded k s sentinel (r+1)
  | p :: ps =>
    if excluded k s p (r+1) then true else
      let first := ps.headD sentinel
      let checked := eachPower k s p first r
        (fun x y => scalarRange L k s p p && next x y first ps) 16 1 1
      checked && eachPrime L k s r sentinel next ps

/-- First four prime powers have been selected and their proper divisor cover
proved. 'ps' starts immediately after their largest prime. -/
def afterFourOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  decide (2*k ≤ s) || eachPrime L k s 2 sentinel
    (fun x y _ rest => eachPrime L x y 1 sentinel
      (fun u v first _ => terminalOK L u v first) rest) ps

end OMA.WeirdSeven.H3

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3

namespace OMA.WeirdTwelve

abbrev SeedLookup := List (ℕ×ℕ) → Option ℕ

def SeedLookupSound (find : SeedLookup) : Prop :=
  ∀ {fs L}, find fs = some L → GrowCover (factValue fs) L

/-- A zero label asks for an initial seed. A failed scalar extension of a positive
label asks for a repair of the complete new prefix. -/
def coverStep (seed repair : SeedLookup) (fs : List (ℕ×ℕ)) (k s L p e : ℕ) : ℕ :=
  let newFs := fs ++ [(p,e)]
  if L = 0 then (seed newFs).getD 0 else
    if scalarRange L k s p p then L else (repair newFs).getD 0

private theorem positiveLookup {find : SeedLookup} (sound : SeedLookupSound find)
    (fs : List (ℕ×ℕ)) (hpos : 0 < (find fs).getD 0) :
    GrowCover (factValue fs) ((find fs).getD 0) := by
  cases h : find fs with
  | none => simp [h] at hpos
  | some L => simpa [h] using (sound h)

private theorem stepSigma (n : ℕ) : sigma 1 n = n.properDivisors.sum id + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

theorem scalarGrowStep {pre : List (ℕ×ℕ)} {p e L : ℕ}
    (valid : factValid (pre ++ [(p,e)]) = true) (he : 0 < e)
    (hL : 0 < L) (base : GrowCover (factValue pre) L)
    (check : scalarRange L (factValue pre) (factSigma pre) p p = true) :
    GrowCover (factValue (pre ++ [(p,e)])) L := by
  obtain ⟨hv, hs, hcop⟩ := factValid_append_split valid
  have hp : p.Prime := by simpa [factValid, factValue] using hs
  have hc : p.Coprime (factValue pre) :=
    (Nat.coprime_pow_left_iff he _ _).mp (by simpa [factValue] using hcop.symm)
  have hm := sigmaFact pre hv
  rw [stepSigma] at hm
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq, ← hm, Nat.add_sub_cancel] at check
  obtain ⟨⟨hS,small⟩,large⟩ := check
  have h := coverPrimePowerScalar (e:=e) hp (factValue_pos_of_valid hv) hc (stepSigma _)
    hL hS base small large
  rw [stepSigma, Nat.add_sub_cancel] at h
  simpa only [factValue_append_factors, factValue, Nat.mul_one] using h

theorem coverStep_sound {seed repair : SeedLookup} (seedOk : SeedLookupSound seed)
    (repairOk : SeedLookupSound repair) {pre : List (ℕ×ℕ)} {p e L : ℕ}
    (hv : factValid (pre ++ [(p,e)]) = true) (he : 0 < e)
    (base : L = 0 ∨ GrowCover (factValue pre) L) :
    let L' := coverStep seed repair pre (factValue pre) (factSigma pre) L p e
    0 < L' → GrowCover (factValue (pre ++ [(p,e)])) L' := by
  dsimp only [coverStep]
  split
  · exact positiveLookup seedOk _
  · rename_i hn
    split
    · rename_i hgood
      exact fun hL => scalarGrowStep hv he hL (base.resolve_left hn) hgood
    · exact positiveLookup repairOk _

end OMA.WeirdTwelve

namespace OMA.WeirdTwelve

abbrev StopTest12 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Products of the first m lower bounds and of their predecessors. -/
def minRest12 (sentinel : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | m+1, [] => (sentinel^(m+1), (sentinel-1)^(m+1))
  | m+1, p::ps =>
    let z := minRest12 sentinel m ps
    (p*z.1, (p-1)*z.2)

def cut12 (k s u v : ℕ) : Bool :=
  decide (10^21 ≤ k*u ∨ s*u ≤ 2*k*v)

/-- Try successive exponents at p while the new proper prefix can still occur. -/
def powers12 (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then true
    else step (e+1) x y && powers12 k s p u step fuel (e+1) zz gg

/-- Enumerate possible next primes. An exhausted atlas still requires a cutoff. -/
def primes12 (sentinel r k s : ℕ)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let z := minRest12 sentinel (r+1) []
    cut12 k s z.1 z.2
  | p::ps =>
    let z := minRest12 sentinel r ps
    cut12 k s (p*z.1) ((p-1)*z.2) ||
      (powers12 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primes12 sentinel r k s step ps)

def guarded12 (stop : StopTest12) (sentinel remaining k s L : ℕ) (ps : List ℕ) : Bool :=
  let z := minRest12 sentinel remaining ps
  decide (2*k ≤ s) || cut12 k s z.1 z.2 ||
    (decide (0 < L) && stop k s L (ps.headD sentinel) remaining z.1)

/-- Every unresolved prefix with one prime left explicitly fails. -/
def dfs12 (stop : StopTest12) (seed repair : SeedLookup) (sentinel : ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | 1, _, k, s, L, ps => guarded12 stop sentinel 1 k s L ps
  | r+2, fs, k, s, L, ps =>
    guarded12 stop sentinel (r+2) k s L ps ||
      primes12 sentinel (r+1) k s (fun p e x y post =>
        dfs12 stop seed repair sentinel (r+1) (fs ++ [(p,e)]) x y
          (coverStep seed repair fs k s L p e) post) ps

theorem guarded12_cases {stop : StopTest12} {sentinel remaining k s L : ℕ} {ps : List ℕ}
    (ok : guarded12 stop sentinel remaining k s L ps = true) :
    (2*k ≤ s) ∨
      (cut12 k s (minRest12 sentinel remaining ps).1
        (minRest12 sentinel remaining ps).2 = true) ∨
      (0 < L ∧ stop k s L (ps.headD sentinel) remaining
        (minRest12 sentinel remaining ps).1 = true) := by
  simpa only [guarded12, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    or_assoc] using ok

theorem dfs12_cases {stop : StopTest12} {seed repair : SeedLookup}
    {sentinel r k s L : ℕ} {fs : List (ℕ×ℕ)} {ps : List ℕ}
    (ok : dfs12 stop seed repair sentinel (r+2) fs k s L ps = true) :
    guarded12 stop sentinel (r+2) k s L ps = true ∨
    primes12 sentinel (r+1) k s (fun p e x y post =>
      dfs12 stop seed repair sentinel (r+1) (fs ++ [(p,e)]) x y
        (coverStep seed repair fs k s L p e) post) ps = true := by
  simpa only [dfs12, Bool.or_eq_true] using ok

end OMA.WeirdTwelve

namespace OMA.WeirdTwelve

/-- All children that the exponent loop visits before its numerical cutoff. -/
def powerChildren12 {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → List α
  | 0, _, _, _ => []
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then []
    else emit (e+1) x y :: powerChildren12 k s p u emit fuel (e+1) zz gg

theorem powerChildren_spec12 {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α)
    (ok : α → Bool) (fuel e z g : ℕ) :
    (powerChildren12 k s p u emit fuel e z g).all ok =
      powers12 k s p u (fun e x y => ok (emit e x y)) fuel e z g := by
  induction fuel generalizing e z g with
  | zero => rfl
  | succ fuel ih => simp only [powerChildren12, powers12]; split <;> simp [ih]

/-- An exhausted atlas is accepted only when its sentinel gives a cutoff. -/
def primeChildren12 {α : Type} (v r k s : ℕ) (emit : ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    List ℕ → Option (List α)
  | [] => let z := minRest12 v (r+1) []
          if cut12 k s z.1 z.2 then some [] else none
  | p::ps =>
    let z := minRest12 v r ps
    if cut12 k s (p*z.1) ((p-1)*z.2) then some []
    else (primeChildren12 v r k s emit ps).map fun tail =>
      powerChildren12 k s p z.1 (fun e x y => emit p e x y ps) 48 0 1 1 ++ tail

theorem primeChildren_spec12 {α : Type} (v r k s : ℕ)
    (emit : ℕ → ℕ → ℕ → ℕ → List ℕ → α) (ok : α → Bool) (ps : List ℕ) :
    ((primeChildren12 v r k s emit ps).map (List.all · ok)).getD false =
      primes12 v r k s (fun p e x y post => ok (emit p e x y post)) ps := by
  induction ps with
  | nil => simp only [primeChildren12, primes12]; split <;> simp_all
  | cons p ps ih =>
    rw [primeChildren12, primes12]
    split
    · simp_all
    · rename_i h
      rw [← ih]
      cases hh : primeChildren12 v r k s emit ps <;>
        simp_all [List.all_append, powerChildren_spec12]

structure KernelNode12 where
  fs : List (ℕ × ℕ)
  k : ℕ
  s : ℕ
  L : ℕ
  post : List ℕ
  deriving DecidableEq, Repr

def nodeTest12 (stop : StopTest12) (seed repair : SeedLookup) (v r : ℕ) (n : KernelNode12) : Bool :=
  dfs12 stop seed repair v r n.fs n.k n.s n.L n.post

def childNodes12 (seed repair : SeedLookup) (v r : ℕ) (n : KernelNode12) :
    Option (List KernelNode12) :=
  primeChildren12 v (r+1) n.k n.s (fun p e x y post =>
    ⟨n.fs ++ [(p,e)], x, y, coverStep seed repair n.fs n.k n.s n.L p e, post⟩) n.post

/-- Discharge the enumeration using a separately verified list of successor states.
The successor certificates can be opaque theorems. -/
theorem nodeOfChildren12 (stop : StopTest12) (seed repair : SeedLookup)
    (v r : ℕ) (n : KernelNode12) (children : List KernelNode12)
    (enumerated : childNodes12 seed repair v r n = some children)
    (closed : children.all (nodeTest12 stop seed repair v (r+1)) = true) :
    nodeTest12 stop seed repair v (r+2) n = true := by
  unfold childNodes12 at enumerated
  have h := primeChildren_spec12 v (r+1) n.k n.s
    (fun p e x y post => KernelNode12.mk (n.fs ++ [(p,e)]) x y
      (coverStep seed repair n.fs n.k n.s n.L p e) post)
    (nodeTest12 stop seed repair v (r+1)) n.post
  rw [enumerated] at h
  change children.all _ = _ at h
  rw [closed] at h
  change dfs12 _ _ _ _ _ _ _ _ _ _ = _
  rw [dfs12, Bool.or_eq_true]
  exact Or.inr h.symm

theorem kernelAllJoin12 {α : Type} {ok : α → Bool} {xs ys : List α}
    (left : xs.all ok = true) (right : ys.all ok = true) :
    (xs ++ ys).all ok = true := by simp [List.all_append, left, right]

theorem kernelAllOne12 {α : Type} {ok : α → Bool} {x : α} (h : ok x = true) :
    [x].all ok = true := by simp [h]

end OMA.WeirdTwelve

/- Batch certificates for consecutive children in a DFS frontier. -/
namespace OMA.WeirdTwelve

def childSlice12 {α : Type} (ok : α → Bool) (xs : List α) (i width : ℕ) : Prop :=
  ((xs.drop i).take width).all ok = true

def childSuffix12 {α : Type} (ok : α → Bool) (xs : List α) (i : ℕ) : Prop :=
  (xs.drop i).all ok = true

instance {α : Type} {ok : α → Bool} {xs : List α} {i width : ℕ} :
    Decidable (childSlice12 ok xs i width) := inferInstanceAs (Decidable (_ = true))

theorem suffixOfSlice12 {α : Type} {ok : α → Bool} {xs : List α} {i width : ℕ}
    (batch : childSlice12 ok xs i width) (tail : childSuffix12 ok xs (i+width)) :
    childSuffix12 ok xs i := by
  change (xs.drop i).all ok = true
  rw [← List.drop_take_append_drop xs i width, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨batch,tail⟩

theorem suffixEnd12 {α : Type} {ok : α → Bool} {xs : List α} {i : ℕ}
    (ended : xs.drop i = []) : childSuffix12 ok xs i := by simp [childSuffix12, ended]

theorem sliceOne12 {α : Type} {ok : α → Bool} {xs : List α} {i : ℕ} {x : α}
    (one : (xs.drop i).take 1 = [x]) (accepted : ok x = true) :
    childSlice12 ok xs i 1 := by simp [childSlice12, one, accepted]

theorem nodeOfSuffix12 {stop : StopTest12} {seed repair : SeedLookup} {v r : ℕ} {n : KernelNode12}
    (present : (childNodes12 seed repair v r n).isSome = true)
    (closed : childSuffix12 (nodeTest12 stop seed repair v (r+1))
      ((childNodes12 seed repair v r n).getD []) 0) :
    nodeTest12 stop seed repair v (r+2) n = true := by
  cases hc : childNodes12 seed repair v r n with
  | none => simp [hc] at present
  | some xs =>
    exact nodeOfChildren12 stop seed repair v r n xs hc (by simpa [childSuffix12,hc] using closed)
end OMA.WeirdTwelve

namespace OMA.WeirdSeven

theorem factValuePos {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : 0 < factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have h : 2 ≤ p := (pr _ (.head _)).1
    exact Nat.mul_pos (pow_pos (by omega : 0 < p) e)
      (ih fun a ha => pr a (.tail _ ha))

theorem minProdLe {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp,he⟩ := pr (p,e) (.head _)
    change 2 ≤ p at hp
    change 1 ≤ e at he
    have h : p^1 ≤ p^e := Nat.pow_le_pow_right (by omega) he
    rw [pow_one] at h
    exact Nat.mul_le_mul h (ih fun a ha => pr a (.tail _ ha))

private theorem sigmaProdLeValueProd {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    factSigma t * (t.map fun a => a.1 - 1).prod ≤ factValue t * (t.map Prod.fst).prod := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have hp : 2 ≤ p := (pr _ (.head _)).1
    have hg : geom p e * (p - 1) ≤ p^e * p := by
      rw [geom, geom_sum_mul_of_one_le (show 1 ≤ p by omega), pow_succ]
      exact Nat.sub_le _ _
    have ht := ih fun a ha => pr a (.tail _ ha)
    simpa only [factSigma, factValue, List.map_cons, List.prod_cons, mul_comm, mul_left_comm,
      mul_assoc] using Nat.mul_le_mul hg ht

theorem upperForTrace {x y : ℕ} {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2)
    (ab : 2 * (x * factValue t) < y * factSigma t) :
    2*x*(t.map fun a => a.1-1).prod < y*(t.map Prod.fst).prod := by
  have hpos : 0 < (t.map fun a => a.1 - 1).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (pr a ha).1)
  have h₁ := Nat.mul_lt_mul_of_pos_right ab hpos
  have h₂ := Nat.mul_le_mul_left y (sigmaProdLeValueProd pr)
  refine lt_of_mul_lt_mul_right (a := factValue t) ?_ (Nat.zero_le _)
  calc
    _ = (2 * (x * factValue t)) * (t.map fun a => a.1-1).prod := by ac_rfl
    _ < _ := h₁
    _ = y * (factSigma t * (t.map fun a => a.1-1).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

end OMA.WeirdSeven

namespace OMA.WeirdSeven

private theorem prefixProductFloor {t : List (ℕ × ℕ)} {p : ℕ}
    (h : ∀ a ∈ t, p ≤ a.1) :
    p^t.length ≤ (t.map Prod.fst).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

private theorem commonPrimeRatio {t : List (ℕ × ℕ)} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ a ∈ t, p ≤ a.1) :
    (p-1)^t.length * (t.map Prod.fst).prod ≤
    p^t.length * (t.map fun a => a.1-1).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have hq := h a (.head _)
    have h1 : p-1 + 1 = p := by omega
    have h2 : a.1-1 + 1 = a.1 := by omega
    have step : (p-1) * a.1 ≤ p * (a.1-1) := by
      nlinarith only [h1, h2, hq, congrArg (fun n => n * a.1) h1,
        congrArg (fun n => p * n) h2]
    have sub := ih fun b hb => h b (.tail _ hb)
    simpa only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, mul_assoc,
      mul_comm, mul_left_comm] using Nat.mul_le_mul step sub

/-- Bound the next prime from the size and abundance of every completion. -/
theorem prefixCut {k s p cap : ℕ} {t : List (ℕ × ℕ)}
    (hp : 2 ≤ p) (h : ∀ a ∈ t, p ≤ a.1 ∧ 1 ≤ a.2)
    (hcap : k*factValue t < cap) (hab : 2*(k*factValue t) < s*factSigma t) :
    k*p^t.length < cap ∧ 2*k*(p-1)^t.length < s*p^t.length := by
  have hmin := fun a ha => (h a ha).1
  have hfac : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2 :=
    fun a ha => ⟨hp.trans (h a ha).1, (h a ha).2⟩
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left k ((prefixProductFloor hmin).trans (minProdLe hfac))) hcap, ?_⟩
  have hab' := upperForTrace hfac hab
  have hr := commonPrimeRatio hp hmin
  let D := (t.map fun a => a.1-1).prod
  refine lt_of_mul_lt_mul_right (a := D) ?_ (Nat.zero_le _)
  calc
    (2*k*(p-1)^t.length)*D = (2*k*D)*(p-1)^t.length := by ac_rfl
    _ < (s*(t.map Prod.fst).prod)*(p-1)^t.length :=
      Nat.mul_lt_mul_of_pos_right hab' (pow_pos (by omega) _)
    _ = s*((p-1)^t.length*(t.map Prod.fst).prod) := by ac_rfl
    _ ≤ s*(p^t.length*D) := Nat.mul_le_mul_left s hr
    _ = _ := by ac_rfl

/-- A homogeneous form of Bernoulli's inequality, valid for every positive p. -/
private theorem prefixBernoulli {p : ℕ} (hp : 0 < p) (m : ℕ) :
    p^(m+1) ≤ p*(p-1)^m + m*p^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : p - 1 + 1 = p := by omega
    have hmul := Nat.mul_le_mul_right (p-1) ih
    have hlo := Nat.mul_le_mul_left (m*p^m) (Nat.sub_le p 1)
    calc
      p^(m+1+1) = p^(m+1)*(p-1) + p^(m+1) := by
        rw [pow_succ p (m+1), ← Nat.mul_succ]
        exact congrArg (p^(m+1) * ·) hsplit.symm
      _ ≤ (p*(p-1)^m + m*p^m)*(p-1) + p^(m+1) := Nat.add_le_add_right hmul _
      _ = p*(p-1)^(m+1) + (m*p^m)*(p-1) + p^(m+1) := by rw [pow_succ (p-1)]; ring
      _ ≤ p*(p-1)^(m+1) + (m*p^m)*p + p^(m+1) := by omega
      _ = p*(p-1)^(m+1) + (m+1)*p^(m+1) := by rw [pow_succ p]; ring

/-- The scalar bound gives a finite prime loop whenever the prefix is deficient. -/
theorem prefixPrimeScalar {k s p m : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (hm : 0 < m)
    (hu : 2*k*(p-1)^m < s*p^m) : p*(2*k-s) < 2*k*m := by
  by_cases hsk : s ≤ 2*k
  · have hb := Nat.mul_le_mul_left (2*k) (prefixBernoulli (by omega : 0 < p) m)
    have hscaled := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < p)
    have hsub := Nat.sub_add_cancel hsk
    have hsubst := congrArg (fun a : ℕ => a * p * p^m) hsub
    rw [pow_succ] at hb
    refine lt_of_mul_lt_mul_right (a := p^m) ?_ (Nat.zero_le _)
    nlinarith only [hb, hscaled, hsubst]
  · have hz : 2*k-s = 0 := by omega
    rw [hz, Nat.mul_zero]
    positivity

end OMA.WeirdSeven

/- A necessary size bound for a deficient cofactor after each prime is omitted. -/

namespace OMA.WeirdTwelve
open Finset

private theorem prod_lt_one_of_sum_lt_card {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hp : ∀ x ∈ t, 0 < f x) (hs : ∑ x ∈ t, f x < (t.card : ℝ)) :
    ∏ x ∈ t, f x < 1 := by
  have H := Finset.sum_le_sum (fun x hx => Real.log_le_sub_one_of_pos (hp x hx))
  rw [Finset.sum_sub_distrib] at H
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at H
  have HL : Real.log (∏ x ∈ t, f x) < 0 := by
    rw [Real.log_prod (fun x hx => (hp x hx).ne')]
    linarith
  by_contra! h
  exact HL.not_ge (Real.log_nonneg h)

theorem sizeOfOmissions (T : Finset ℕ) (A B : ℕ) (hc : 1 < T.card)
    (ha : 0 < A) (hb : 0 < B) (hp : ∀ p ∈ T, 0 < p)
    (conditions : ∀ q ∈ T, (A : ℝ) * (∑ p ∈ T.erase q, (p : ℝ)⁻¹) < B) :
    (A * (T.card-1))^T.card < B^T.card * ∏ p ∈ T, p := by
  let S : ℝ := ∑ p ∈ T, (p : ℝ)⁻¹
  let m : ℝ := T.card
  have mpos : 0 < m := by dsimp [m]; exact_mod_cast (show 0<T.card by omega)
  have mone : 1 < m := by dsimp [m]; exact_mod_cast hc
  have apos : (0:ℝ) < A := by exact_mod_cast ha
  have bpos : (0:ℝ) < B := by exact_mod_cast hb
  have e (q) (hq : q ∈ T) : (A : ℝ)*S-A*(q:ℝ)⁻¹ < B := by
    have H := T.sum_erase_add (fun p => (p:ℝ)⁻¹) hq
    have G := conditions q hq
    dsimp [S]
    rw [← H]
    linarith
  have g := Finset.sum_lt_sum_of_nonempty (show T.Nonempty from Finset.card_pos.mp (by omega)) e
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at g
  change m*((A:ℝ)*S)-A*S < m*B at g
  let z := (A:ℝ)*(m-1)/B
  have zpos : 0 < z := div_pos (mul_pos apos (by linarith)) bpos
  have recSum : z*S < m := by
    dsimp [z]
    rw [div_mul_eq_mul_div, div_lt_iff₀ bpos]
    linarith only [g]
  have good := prod_lt_one_of_sum_lt_card T (fun p => z/(p:ℝ))
    (fun p ph => div_pos zpos (by exact_mod_cast hp p ph)) (by simpa only [div_eq_mul_inv, ← Finset.mul_sum] using recSum)
  rw [Finset.prod_div_distrib, Finset.prod_const] at good
  have Ppos : 0 < ∏ p ∈ T, (p:ℝ) := Finset.prod_pos (fun p ph => by exact_mod_cast hp p ph)
  rw [div_lt_iff₀ Ppos,one_mul] at good
  dsimp [z] at good
  rw [div_pow, div_lt_iff₀ (pow_pos bpos _)] at good
  have hcast : ((T.card-1:ℕ):ℝ) = m-1 := by rw [Nat.cast_sub (show 1≤T.card by omega)]; simp [m]
  rw [mul_comm] at good
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  simpa only [hcast,mul_comm] using good

end OMA.WeirdTwelve

/- Lower bounds on the size of a primitive abundant multiple of a fixed divisor. -/

namespace OMA.WeirdTwelve

open Finset ArithmeticFunction

private theorem reciprocalEstimate (U : Finset ℕ) (pos : ∀ p ∈ U, 0<p) :
    1 + ∑ p ∈ U, (p:ℝ)⁻¹ ≤ ∏ p ∈ U, ((p:ℝ)+1)/p := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hn ih =>
    have pp : (0:ℝ)<p := by exact_mod_cast pos p (by simp)
    have h := ih (fun x hx => pos x (by simp [hx]))
    rw [Finset.sum_insert hn,Finset.prod_insert hn]
    have ep : (((p:ℝ)+1)/p)=1+(p:ℝ)⁻¹ := by field_simp
    rw [ep]
    have P : 0 ≤ ∑ q ∈ U, (q:ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have z := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+(p:ℝ)⁻¹ by positivity)
    nlinarith [mul_nonneg (inv_nonneg.mpr pp.le) P]

private theorem sigmaAtPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp

theorem primitiveSizeFilter {n b : ℕ} (hn : n≠0) (hb : b≠0) (bd : b∣n)
    (hc : b.primeFactors.card+1 < n.primeFactors.card)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    let m := n.primeFactors.card-b.primeFactors.card
    b * (sigma 1 b * (m-1))^m < n * (2*b-sigma 1 b)^m := by
  let T := n.primeFactors \ b.primeFactors
  have cardT : T.card=n.primeFactors.card-b.primeFactors.card :=
    Finset.card_sdiff_of_subset (Nat.primeFactors_mono bd hn)
  have hm : 1<T.card := by omega
  have inf (p) (h:p∈T) : p.Prime ∧ b.Coprime p := by
    obtain ⟨hpn,hnp⟩ := Finset.mem_sdiff.mp h
    have hp := Nat.prime_of_mem_primeFactors hpn
    exact ⟨hp,(hp.coprime_iff_not_dvd.mpr (fun hd => hnp (hp.mem_primeFactors hd hb))).symm⟩
  have hT : T ⊆ n.primeFactors := Finset.sdiff_subset
  have dprod : b * ∏ p ∈ T,p ∣ n := by
    apply (Nat.coprime_prod_right_iff.mpr fun p hp => (inf p hp).2).mul_dvd_of_dvd_of_dvd bd
    exact (Finset.prod_dvd_prod_of_subset T n.primeFactors id hT).trans n.prod_primeFactors_dvd
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dprod
  have bdef : sigma 1 b < 2*b := by
    have ne : b≠n := by rintro rfl; omega
    have h := prim b (Nat.mem_properDivisors.mpr ⟨bd,lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) bd) ne⟩)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at h
    omega
  have positiveSig : 0 < sigma 1 b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have cert := sizeOfOmissions T (sigma 1 b) (2*b-sigma 1 b) hm positiveSig (by omega) (fun p hp => (inf p hp).1.pos) (by
    intro q hq
    let U := T.erase q
    have sub : U ⊆ T := Finset.erase_subset _ _
    have eqprod : (∏ p ∈ U,p)*q = ∏ p ∈ T,p := T.prod_erase_mul id hq
    have d : b*(∏ p ∈ U,p) ∣ n := by
      apply dvd_trans _ dprod
      rw [←eqprod,←Nat.mul_assoc]
      exact dvd_mul_right _ _
    have apos : 0 < b*∏ p ∈ U,p :=
      Nat.mul_pos (Nat.pos_of_ne_zero hb) (Finset.prod_pos (fun p hp => (inf p (sub hp)).1.pos))
    have less : b*(∏ p ∈ U,p) < n := by
      have lt := lt_mul_of_one_lt_right apos (inf q hq).1.one_lt
      rw [Nat.mul_assoc,eqprod] at lt
      exact lt.trans_le bound
    have xn := prim _ (Nat.mem_properDivisors.mpr ⟨d,less⟩)
    have sx : sigma 1 (b * ∏ p ∈ U,p) < 2*(b*∏ p ∈ U,p) := by
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at xn
      omega
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_prod_right_iff.mpr fun p hp => (inf p (sub hp)).2),
      isMultiplicative_sigma.map_prod_of_subset_primeFactors n U (sub.trans hT)] at sx
    have E : (∏ p ∈ U,sigma 1 p) = ∏ p ∈ U,(p+1) := Finset.prod_congr rfl (fun p hp => sigmaAtPrime (inf p (sub hp)).1)
    rw [E] at sx
    have xr : (sigma 1 b:ℝ)*(∏ p ∈ U,((p:ℝ)+1)) < 2*(b:ℝ)*(∏ p ∈ U,(p:ℝ)) := by
      have sx' := (Nat.cast_lt (α := ℝ)).mpr sx
      push_cast at sx'
      linarith only [sx']
    have pp : 0 < ∏ p ∈ U,(p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (inf p (sub hp)).1.pos)
    have rx := reciprocalEstimate U (fun p hp => (inf p (sub hp)).1.pos)
    rw [Finset.prod_div_distrib] at rx
    have bx : (sigma 1 b:ℝ) * ((∏ p ∈ U,((p:ℝ)+1))/(∏ p ∈ U,(p:ℝ))) < 2*(b:ℝ) := by
      rw [←mul_div_assoc, div_lt_iff₀ pp]
      exact xr
    have sxr := lt_of_le_of_lt (mul_le_mul_of_nonneg_left rx (Nat.cast_nonneg _)) bx
    change (sigma 1 b:ℝ) * (∑ p ∈ U,(p:ℝ)⁻¹) < ((2*b-sigma 1 b:ℕ):ℝ)
    rw [Nat.cast_sub bdef.le]
    push_cast
    linarith)
  dsimp only
  rw [← cardT]
  calc
    b * (sigma 1 b*(T.card-1))^T.card < b*((2*b-sigma 1 b)^T.card*∏ p ∈ T,p) :=
      Nat.mul_lt_mul_of_pos_left cert (Nat.pos_of_ne_zero hb)
    _ = (b*∏ p ∈ T,p)*(2*b-sigma 1 b)^T.card := by ac_rfl
    _ ≤ n*(2*b-sigma 1 b)^T.card := Nat.mul_le_mul_right _ bound

end OMA.WeirdTwelve

namespace OMA.WeirdTwelve
open OMA.WeirdSeven ArithmeticFunction

def sortedFactors (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map fun p => (p,n.factorization p)

structure Actual (n : ℕ) (fs : List (ℕ × ℕ)) : Prop where
  value : factValue fs = n
  valid : factValid fs = true
  sigma_eq : sigma 1 n = factSigma fs
  sorted : fs.Pairwise (fun a b => a.1 < b.1)
  factors : ∀ a ∈ fs, a.1.Prime ∧ Odd a.1 ∧ 0 < a.2
  card : fs.length = n.primeFactors.card
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

theorem sortedFactors_actual {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : Actual n (sortedFactors n) := by
  obtain ⟨val,valid,pos⟩ := factors_of_primeFactorsList ab.pos.ne' n.primeFactors.sort
    (Finset.sort_nodup ..) (by simp)
  refine ⟨val,valid,?_,?_,?_,by simp [sortedFactors],ab,prim⟩
  · exact (congrArg (sigma 1) val.symm).trans (sigmaFact _ valid)
  · simpa [sortedFactors, List.pairwise_map] using
      List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  · intro a ha
    obtain ⟨hp,he⟩ := pos a ha
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
    exact ⟨hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by simpa using hp')), he⟩

theorem twelveFactorization {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card=12) :
    ∃ e tail, sortedFactors n = (3,e)::tail ∧ tail.length=11 ∧ Actual n ((3,e)::tail) := by
  have f := sortedFactors_actual ho ab prim
  have hl := f.card.trans hc
  obtain ⟨⟨p,e⟩,tail,ht,hlen⟩ := List.length_eq_succ_iff.mp hl
  have eqf := ht.symm
  rw [eqf] at f
  have mem3 : (3,n.factorization 3) ∈ sortedFactors n := by
    apply List.mem_map.mpr
    exact ⟨3, by simpa using Nat.mem_primeFactors.mpr ⟨by decide, h3, ab.pos.ne'⟩, rfl⟩
  have hp := f.factors (p,e) (.head _)
  have hp2 := hp.1.two_le
  have hpo : Odd p := hp.2.1
  have head3 : p=3 := by
    rw [eqf] at mem3
    rcases List.mem_cons.mp mem3 with h | h
    · exact (congrArg Prod.fst h).symm
    · have lt := (List.pairwise_cons.mp f.sorted).1 _ h
      change p<3 at lt
      have opp := hpo.not_two_dvd_nat
      omega
  subst p
  exact ⟨e,tail,eqf,hlen,f⟩

theorem factSigma_append (xs ys : List (ℕ × ℕ)) :
    factSigma (xs++ys) = factSigma xs * factSigma ys := by
  induction xs with
  | nil => simp [factSigma]
  | cons a xs ih => obtain ⟨p,e⟩ := a; simp [factSigma,ih,Nat.mul_assoc]

theorem factorSupport {xs : List (ℕ × ℕ)} (hp : ∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) :
    (factValue xs).primeFactors = (xs.map Prod.fst).toFinset := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨pr,he⟩ := hp (p,e) (.head _)
    have htail := fun b hb => hp b (List.mem_cons_of_mem (p,e) hb)
    have ht := factValuePos (fun b hb => ⟨(htail b hb).1.two_le,(htail b hb).2⟩)
    rw [factValue, Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) ht.ne',
      Nat.primeFactors_pow p (by exact Nat.ne_of_gt he), pr.primeFactors, ih htail]
    simp

theorem Actual.prefixAM {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hm : 1 < tail.length) :
    factValue pre * (factSigma pre * (tail.length-1)) ^ tail.length <
      n * (2*factValue pre-factSigma pre)^tail.length := by
  obtain ⟨hp,_,_⟩ := factValid_append_split f.valid
  have pp := factValue_pos_of_valid hp
  have hval := f.value
  rw [factValue_append_factors] at hval
  have dvd : factValue pre ∣ n := ⟨factValue tail,hval.symm⟩
  have hpairs := (List.pairwise_append.mp f.sorted).1
  have hd : (pre.map Prod.fst).Nodup := by
    apply List.Pairwise.imp (fun {a b : ℕ} => Nat.ne_of_lt)
    simpa [List.pairwise_map] using hpairs
  have hcard : (factValue pre).primeFactors.card = pre.length := by
    rw [factorSupport (fun a ha => by
      have h := f.factors a (List.mem_append_left _ ha)
      exact ⟨h.1,h.2.2⟩), List.toFinset_card_of_nodup hd,List.length_map]
  have htot := f.card
  rw [List.length_append] at htot
  have cut := primitiveSizeFilter f.abundant.pos.ne' pp.ne' dvd (by omega) f.primitive
  dsimp only at cut
  rwa [hcard,←htot,Nat.add_sub_cancel_left,sigmaFact pre hp] at cut

theorem Actual.prefixBounds {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n<cap) {p : ℕ} (hp : 2 ≤ p) (hfloor : ∀ a ∈ tail, p ≤ a.1) :
    factValue pre*p^tail.length < cap ∧
      2*factValue pre*(p-1)^tail.length < factSigma pre*p^tail.length := by
  have hval := f.value
  rw [factValue_append_factors] at hval
  apply prefixCut hp (fun a ha => ⟨hfloor a ha,(f.factors a (List.mem_append_right _ ha)).2.2⟩) (hval ▸ hc)
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  rw [hval,← hs, sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have ab := f.abundant
  unfold Nat.Abundant at ab
  omega

/-- The atlas may end before the largest actual factor. -/
theorem atlasLowerMatch {atlas : List ℕ} {tail : List (ℕ × ℕ)}
    (ha : atlas.Pairwise (· < ·)) (ht : tail.Pairwise (fun a b => a.1 < b.1))
    (hlen : tail.length ≤ atlas.length)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    List.Forall₂ (fun p a => p ≤ a.1) (atlas.take tail.length) tail := by
  induction tail generalizing atlas with
  | nil => simp
  | cons a tail ih =>
    cases atlas with
    | nil => simp at hlen
    | cons p ps =>
      have ha' := List.pairwise_cons.mp ha
      have ht' := List.pairwise_cons.mp ht
      have ple : p ≤ a.1 := by
        rcases hcover a (.head _) with h | h
        · rcases List.mem_cons.mp h with e | m
          · exact e.ge
          · exact (ha'.1 _ m).le
        · exact h p (.head _)
      simp only [List.length_cons,List.take_succ_cons]
      refine .cons ple ?_
      apply ih ha'.2 ht'.2 (by simpa using hlen)
      intro b mb
      rcases hcover b (.tail _ mb) with h | h
      · left
        rcases List.mem_cons.mp h with eq | mem
        · have blt := ht'.1 b mb
          omega
        · exact mem
      · exact Or.inr fun q mq => h q (.tail _ mq)

theorem matchedFloors {ls : List ℕ} {t : List (ℕ × ℕ)}
    (match' : ls.Forall₂ (fun p a => p ≤ a.1) t) (hp : ∀ p∈ls, 2 ≤ p) :
    ls.prod ≤ (t.map Prod.fst).prod ∧
    (ls.map (·-1)).prod * (t.map Prod.fst).prod ≤
      ls.prod * (t.map (fun a => a.1-1)).prod := by
  induction match' with
  | nil => simp
  | @cons p a ls t h _ ih =>
    obtain ⟨lo,ratio⟩ := ih (fun q mq => hp q (.tail _ mq))
    have p2 := hp p (.head _)
    have step : (p-1)*a.1 ≤ p*(a.1-1) := by
      have q1 : a.1-1+1=a.1 := by omega
      have p1 : p-1+1=p := by omega
      nlinarith only [h, congrArg (· * a.1) p1, congrArg (p * ·) q1]
    refine ⟨Nat.mul_le_mul h lo, ?_⟩
    simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm]
      using Nat.mul_le_mul step ratio

theorem Actual.prefixMatched {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {floors : List ℕ}
    (mt : floors.Forall₂ (fun p a => p ≤ a.1) tail) (hp : ∀ p∈floors, 2 ≤ p) :
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  obtain ⟨low,ratio⟩ := matchedFloors mt hp
  have pos : ∀ a∈tail, 2 ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    have h := f.factors a (List.mem_append_right _ ha)
    exact ⟨h.1.two_le,h.2.2⟩
  have val := f.value
  rw [factValue_append_factors] at val
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  have ab : 2*(factValue pre * factValue tail) < factSigma pre * factSigma tail := by
    rw [val,←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have a := f.abundant
    unfold Nat.Abundant at a
    omega
  refine ⟨(Nat.mul_le_mul_left _ (low.trans (minProdLe pos))).trans_lt (val.trans_lt hc), ?_⟩
  have cut := upperForTrace pos ab
  have poss : 0 < (floors.map (·-1)).prod := by
    apply List.prod_pos
    intro q hq
    obtain ⟨p,lp,rfl⟩ := List.mem_map.mp hq
    have h := hp p lp
    omega
  have h₁ := Nat.mul_lt_mul_of_pos_right cut poss
  have h₂ := Nat.mul_le_mul_left (factSigma pre) ratio
  apply lt_of_mul_lt_mul_right (a := (tail.map fun a => a.1-1).prod) _ (Nat.zero_le _)
  calc
    _ = (2*factValue pre*(tail.map fun a => a.1-1).prod) * (floors.map (·-1)).prod := by ac_rfl
    _ < _ := h₁
    _ = factSigma pre * ((floors.map (·-1)).prod * (tail.map Prod.fst).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

theorem Actual.prefixAtlas {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {atlas : List ℕ}
    (sorted : atlas.Pairwise (· < ·)) (hlen : tail.length ≤ atlas.length)
    (hprime : ∀ p ∈ atlas, 2 ≤ p)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    let floors := atlas.take tail.length
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  exact f.prefixMatched hc
    (atlasLowerMatch sorted (List.pairwise_append.mp f.sorted).2.1 hlen hcover)
    (fun p h => hprime p (List.mem_of_mem_take h))

theorem Actual.deficientPrefix {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (ht : tail ≠ []) : factSigma pre < 2 * factValue pre :=
  prefixSigmaLt f.value f.valid (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.2) ht f.primitive

theorem Actual.partialDvd {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    factValue pre * p^u ∣ n := by
  refine ⟨p^(e-u)*factValue tail, ?_⟩
  have h := f.value.symm
  rw [factValue_append_factors,factValue] at h
  have he : p^e = p^u*p^(e-u) := by rw [←pow_add, Nat.add_sub_of_le hu]
  rw [h,he]
  ac_rfl

theorem Actual.deficientPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u < e) :
    sigma 1 (factValue pre*p^u) < 2*(factValue pre*p^u) := by
  obtain ⟨pv,tv,_⟩ := factValid_append_split f.valid
  have kp := factValue_pos_of_valid pv
  have pp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1.one_lt
  have tv' := (factValid_append_split (xs := [(p,e)]) (ys:=tail) tv).2.1
  have tpos := factValue_pos_of_valid tv'
  have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pp hu) kp
  have hval := f.value
  rw [factValue_append_factors,factValue,←Nat.mul_assoc] at hval
  have hl' : factValue pre*p^u < n :=
    hl.trans_le ((Nat.le_mul_of_pos_right _ tpos).trans_eq hval)
  have pr := f.primitive _ (Nat.mem_properDivisors.mpr ⟨f.partialDvd hu.le,hl'⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at pr
  omega

theorem Actual.sigmaPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    sigma 1 (factValue pre*p^u) = factSigma pre * geom p u := by
  obtain ⟨pv,_,cp⟩ := factValid_append_split f.valid
  have hp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1
  have dvd : p^u ∣ factValue ((p,e)::tail) :=
    (pow_dvd_pow p hu).trans (dvd_mul_right _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.of_dvd_right dvd),
    sigmaFact pre pv,sigma_one_apply_prime_pow hp,geom]

theorem Actual.partialBounds {n cap p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hc : n < cap) (hu : u ≤ e)
    (proper : u < e ∨ tail ≠ []) :
    factValue pre*p^u < cap ∧ factSigma pre * geom p u < 2*(factValue pre*p^u) := by
  refine ⟨(Nat.le_of_dvd f.abundant.pos (f.partialDvd hu)).trans_lt hc, ?_⟩
  rcases lt_or_eq_of_le hu with h | rfl
  · rw [←f.sigmaPartial hu]
    exact f.deficientPartial h
  · have fpre : Actual n ((pre ++ [(p,u)])++tail) := by simpa using f
    have cut := fpre.deficientPrefix (by simpa using proper)
    simpa [factSigma_append,factValue_append_factors,factValue,factSigma] using cut

end OMA.WeirdTwelve

namespace OMA.WeirdSeven.H3

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

theorem Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x::ps)) :
    Atlas (x+1) sentinel ps := by
  refine ⟨(h.bounds x (by simp)).2, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro q hq hlt hhi
    have hx := (h.bounds x (by simp)).1
    rcases List.mem_cons.mp (h.complete q hq (by omega) hhi) with eq | mem
    · omega
    · exact mem
  · intro y hy
    exact ⟨(List.pairwise_cons.mp h.sorted).1 y hy,
      (h.bounds y (List.mem_cons_of_mem _ hy)).2⟩

theorem Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (prime : q.Prime) (low : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases high : sentinel ≤ q
  · cases ps with
    | nil => exact high
    | cons x ps => exact le_trans (h.bounds x (by simp)).2.le high
  · have mem := h.complete q prime low (by omega)
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le

theorem eachPrime_sound {L k s r sentinel lo p : ℕ} {ps : List ℕ}
    {next : ℕ → ℕ → ℕ → List ℕ → Bool} (hA : Atlas lo sentinel ps)
    (prime : p.Prime) (lp : lo ≤ p)
    (live : ∀ a, lo ≤ a → a ≤ p → excluded k s a (r+1) = false)
    (ok : eachPrime L k s r sentinel next ps = true) :
    ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
      eachPower k s p (post.headD sentinel) r
        (fun x y => scalarRange L k s p p && next x y (post.headD sentinel) post) 16 1 1 = true := by
  induction ps generalizing lo with
  | nil =>
    have hi : sentinel ≤ p := by
      by_contra! h; have m := hA.complete p prime lp h; simp at m
    exact False.elim (by
      have c := live sentinel hA.le_sentinel hi
      change excluded k s sentinel (r+1) = true at ok
      simp_all)
  | cons x ps ih =>
    have hxlo := (hA.bounds x (by simp)).1
    have hxp : x ≤ p := hA.head_le prime lp
    have hfalse := live x hxlo hxp
    simp only [eachPrime, hfalse, Bool.false_eq_true, if_false, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le hxp with eq | hlt
    · subst p
      exact ⟨ps, hA.tail, ok.1⟩
    · exact ih hA.tail (by omega) (fun a la ap => live a (by omega) ap) ok.2

end OMA.WeirdSeven.H3

open OMA.WeirdSeven.H3
namespace OMA.WeirdTwelve

private def sixFactorial : ℕ := 12696403353658275925965100847566516959580321051449436762275840000000000000

private theorem sixFactorial_eq : sixFactorial = Nat.factorial 55 := by decide +kernel

/-- Above 55, every composite below 1300 has a common factor with 55!. -/
private def sixPrimeTest (n : ℕ) : Bool :=
  if n ≤ 55 then decide n.Prime else n.gcd sixFactorial == 1

private theorem sixPrimeTest_iff {n : ℕ} (hi : n < 1300) :
    sixPrimeTest n = true ↔ n.Prime := by
  by_cases h : n ≤ 55
  · simp [sixPrimeTest, h]
  simp only [sixPrimeTest, h, if_false, beq_iff_eq, sixFactorial_eq]
  change n.Coprime (Nat.factorial 55) ↔ n.Prime
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hsmall : n.minFac ≤ 55 := by
      by_contra! hl
      have hb := Nat.pow_le_pow_left hl 2
      norm_num at hb
      omega
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.minFac_dvd n))
      (hp.dvd_factorial.mpr hsmall)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))


def primeAtlas : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem primeAtlas_eq : primeAtlas =
    (List.range' 4 1296).filter sixPrimeTest := by decide +kernel

theorem primeAtlasFull : Atlas 4 1300 primeAtlas := by
  rw [primeAtlas_eq]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, (sixPrimeTest_iff hh).mpr hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1


end OMA.WeirdTwelve

namespace OMA.WeirdTwelve
open OMA.WeirdSeven OMA.WeirdSeven.H3

private def floorList (v : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m+1, [] => List.replicate (m+1) v
  | m+1, p::ps => p::floorList v m ps

private theorem minRest_eq (v m : ℕ) (ps : List ℕ) :
    minRest12 v m ps = ((floorList v m ps).prod, ((floorList v m ps).map (·-1)).prod) := by
  induction m generalizing ps with
  | zero => simp [floorList,minRest12]
  | succ m ih =>
    cases ps with
    | nil => simp [floorList,minRest12]
    | cons p ps => simp [floorList,minRest12,ih]

private theorem floorList_nil (v m : ℕ) : floorList v m [] = List.replicate m v := by
  cases m  <;> rfl

private theorem paddedMatch {lo v : ℕ} {ps : List ℕ} {t : List (ℕ×ℕ)}
    (A : Atlas lo v ps) (hl : 2  ≤  lo) (st : t.Pairwise (fun a b => a.1  <  b.1))
    (pr : ∀ a∈t, a.1.Prime ∧ lo  ≤  a.1) :
    (floorList v t.length ps).Forall₂ (fun p a => p  ≤  a.1) t ∧
      ∀ p ∈ floorList v t.length ps, 2  ≤  p := by
  induction t generalizing lo ps with
  | nil => simp [floorList]
  | cons a t ih =>
    obtain ⟨ap,low⟩ := pr a (.head _)
    have h := A.head_le ap low
    have st' := List.pairwise_cons.mp st
    cases ps with
    | nil =>
      have h' := ih A hl st'.2 (fun b mb => pr b (.tail _ mb))
      rw [floorList_nil] at h' ⊢
      simp only [List.length_cons,List.replicate_succ]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans A.le_sentinel) (h'.2 p)⟩
    | cons q qs =>
      have qlo := (A.bounds q (.head _)).1
      change q  ≤  a.1 at h
      have h' := ih A.tail (by omega) st'.2 (fun b mb =>
        ⟨(pr b (.tail _ mb)).1, by have := st'.1 b mb; omega⟩)
      simp only [List.length_cons,floorList]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans qlo) (h'.2 p)⟩

theorem Actual.minRestBounds {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    let z := minRest12 v tail.length ps
    factValue pre*z.1  <  10^21 ∧ 2*factValue pre*z.2  <  factSigma pre*z.1 := by
  let st := (List.pairwise_append.mp f.sorted).2.1
  obtain ⟨mt,hp⟩ := paddedMatch A low st (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  simpa only [minRest_eq] using f.prefixMatched cap mt hp

theorem Actual.minRest_le {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo ≤ a.1) :
    (minRest12 v tail.length ps).1 ≤ factValue tail := by
  obtain ⟨mt,hp⟩ := paddedMatch A low (List.pairwise_append.mp f.sorted).2.1 (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  rw [minRest_eq]
  apply (matchedFloors mt hp).1.trans
  apply minProdLe
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1.two_le, h.2.2⟩

theorem Actual.cut12_false {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    cut12 (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
      (minRest12 v tail.length ps).2 = false := by
  obtain ⟨h₁,h₂⟩ := f.minRestBounds cap A low floors
  simp only [cut12, decide_eq_false_iff_not]
  omega

private theorem geom_succ12 (p k : ℕ) : geom p (k+1) = geom p k * p + 1 := by
  unfold geom
  rw [geom_sum_succ,Nat.mul_comm p]

private theorem powers12_extract {k s p u fuel done target : ℕ} {step : ℕ→ℕ→ℕ→Bool}
    (gt : done < target) (hmax : target ≤ done+fuel)
    (live : ∀ i, done < i → i ≤ target → k*p^i*u < 10^21 ∧ s*geom p i < 2*(k*p^i))
    (ok : powers12 k s p u step fuel done (p^done) (geom p done)=true) :
    step target (k*p^target) (s*geom p target)=true := by
  induction fuel generalizing done with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cap,defi⟩ := live (done+1) (by omega) (by omega)
    have pass : ¬(10^21 ≤ k*p^(done+1)*u ∨ 2*(k*p^(done+1)) ≤ s*geom p (done+1)) := by omega
    rw [powers12,←pow_succ,←geom_succ12,if_neg pass,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show done+1 ≤ target by omega) with eq | lt
    · exact eq ▸ ok.1
    · exact ih lt (by omega) (fun i h => live i (by omega)) ok.2

private theorem exp_lt_49 {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) : e < 49 := by
  have h := f.factors (p,e) (List.mem_append_right _ (.head _))
  have p2 : 2 ≤ p := h.1.two_le
  have odd : ¬2∣p := h.2.1.not_two_dvd_nat
  have p3 : 3 ≤ p := by omega
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have vd := Nat.le_of_dvd f.abundant.pos (f.partialDvd (u:=e) le_rfl)
  by_contra! he
  have low : 3^49  ≤  p^e := (Nat.pow_le_pow_left p3 _).trans (Nat.pow_le_pow_right (by omega) he)
  have up := Nat.le_mul_of_pos_left (p^e) vp
  have huge : 10^21  ≤  3^49 := by decide
  omega

theorem Actual.primes12_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (ok : primes12 v tail.length (factValue pre) (factSigma pre) step ps = true) :
    ∃ post, Atlas (p+1) v post ∧
      step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true := by
  have fpd := f.factors (p,e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    exact False.elim (Bool.noConfusion (ok.symm.trans no))
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut12 _ _ (q*(minRest12 v tail.length qs).1) ((q-1)*(minRest12 v tail.length qs).2) = false at no
    simp only [primes12,no,Bool.false_or,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine ⟨qs,A.tail,?_⟩
      have fs : Actual n ((pre ++ [(q,e)])++tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors,factValue,mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre*q^i*(minRest12 v tail.length qs).1  <  10^21 ∧
          factSigma pre*geom q i  <  2*(factValue pre*q^i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers12_extract (step:=fun i x y => step q i x y qs) (done:=0) (fuel:=48) fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2

theorem Actual.initialExponent {n e : ℕ} {tail : List (ℕ×ℕ)}
    (f : Actual n ((3,e)::tail)) (cap : n < 10^21) (hlen : tail.length = 11) :
    1 ≤ e ∧ e ≤ 15 := by
  have fe : Actual n ([(3,e)]++tail) := f
  have low (a) (ha : a ∈ tail) : 4 ≤ a.1 := (List.pairwise_cons.mp f.sorted).1 a ha
  obtain ⟨h,_⟩ := fe.minRestBounds cap primeAtlasFull (by decide) low
  have he := (f.factors (3,e) (.head _)).2.2
  refine ⟨he,?_⟩
  rw [hlen] at h
  have value : (minRest12 1300 11 primeAtlas).1 = 50708377254535 := by decide
  simp only [factValue,Nat.mul_one,value] at h
  by_contra! hbig
  have pow : 3^16 ≤ 3^e := Nat.pow_le_pow_right (by decide) hbig
  omega

end OMA.WeirdTwelve

open ArithmeticFunction

namespace OMA.WeirdTwelve

open OMA.WeirdSeven

private theorem tailFloor {fs : List (ℕ × ℕ)} {b : ℕ}
    (h : ∀ a ∈ fs, b ≤ a.1 ∧ 0 < a.1 ∧ 1 ≤ a.2) : b^fs.length ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue]
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hb,hp,he⟩ := h _ (.head _)
    change b ≤ p at hb
    change 0 < p at hp
    change 1 ≤ e at he
    have hpow : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp he
    simpa only [List.length_cons, factValue, pow_succ'] using
      Nat.mul_le_mul (hb.trans hpow) (ih fun a ha => h a (.tail _ ha))

private theorem widthMult {a v z L : ℕ} (h : a+2*L ≤ v+1) (hl : 1 ≤ L) (hz : 0 < z) :
    z*a+2*L ≤ z*v+1 := by
  have hm := Nat.mul_le_mul_left z (show a+(2*L-1) ≤ v by omega)
  have hw := Nat.le_mul_of_pos_left (2*L-1) hz
  rw [Nat.mul_add] at hm
  omega

private theorem uniformProperSum (k : ℕ) :
    sigma 1 k = k.properDivisors.sum id + k := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

/-- Each appended power increases the admissible next-prime bound Q by that
same power. The fixed M pays for each remaining slot in the size test. -/
theorem tailCoverUniform {fs : List (ℕ × ℕ)} {k b L Q M cap : ℕ}
    (hk : 0 < k) (hL : 1 ≤ L) (hMQ : M ≤ Q) (hMb : M ≤ b*b)
    (hv : factValid fs = true) (hc : k.Coprime (factValue fs))
    (bounds : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2)
    (hsort : fs.Pairwise (fun u v => u.1 ≤ v.1))
    (hfit : k*factValue fs < cap) (hcut : cap ≤ k*Q*M^(fs.length-1))
    (hS : 2*L ≤ k.properDivisors.sum id)
    (small : Q*L+2*L ≤ k.properDivisors.sum id+1)
    (large : k+2*L ≤ b*k.properDivisors.sum id+1)
    (base : Cover k.properDivisors L (k.properDivisors.sum id-L)) :
    Cover (k*factValue fs).properDivisors L ((k*factValue fs).properDivisors.sum id-L) := by
  induction fs generalizing k Q with
  | nil => simpa [factValue] using base
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hp,hpt⟩ := hv.1
    obtain ⟨hbp,he⟩ := bounds _ (.head _)
    change b ≤ p at hbp
    change 1 ≤ e at he
    have zp := pow_pos hp.pos e
    have pz : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
    have bz := hbp.trans pz
    have hrest (a) (ha : a∈t) := bounds a (.tail _ ha)
    rw [factValue] at hfit hc ⊢
    rw [← Nat.mul_assoc] at hfit ⊢
    have hpair := List.pairwise_cons.mp hsort
    have hck := Nat.coprime_mul_iff_right.mp hc
    have hcp := (Nat.coprime_pow_left_iff (by omega : 0 < e) _ _).mp hck.1.symm
    have hcap : cap ≤ k*Q*M^t.length := by simpa using hcut
    have hpQ : p ≤ Q := by
      by_contra! bad
      have htail : M^t.length ≤ factValue t := by
        apply tailFloor
        intro a ha
        have low := hpair.1 a ha
        change p ≤ a.1 at low
        exact ⟨(hMQ.trans bad.le).trans low, hp.pos.trans_le low, (hrest a ha).2⟩
      have hbad : k*Q*M^t.length ≤ k*p^e*factValue t :=
        Nat.mul_le_mul (Nat.mul_le_mul_left k (bad.le.trans pz)) htail
      omega
    have grow := coverPrimePowerScalar (e:=e) hp hk hcp (uniformProperSum k) hL hS base
      (by have := Nat.mul_le_mul_right L hpQ; omega)
      (by have := Nat.mul_le_mul_right (k.properDivisors.sum id) hbp; omega)
    rw [uniformProperSum (k*p^e), Nat.add_sub_cancel] at grow
    by_cases ht : t = []
    · subst t
      simpa [factValue] using grow
    have hlen : 0 < t.length := List.length_pos_iff.mpr ht
    have hsc : p^e*(k.properDivisors.sum id) ≤ (k*p^e).properDivisors.sum id := by
      simpa only [Nat.mul_comm (p^e) k] using scaledProperSum (m:=k) zp
    have hmass := (Nat.le_mul_of_pos_left (k.properDivisors.sum id) zp).trans hsc
    have mzz : M ≤ p^e*p^e := hMb.trans (Nat.mul_le_mul bz bz)
    apply ih (Q := p^e*Q) (Nat.mul_pos hk zp) (hMQ.trans (Nat.le_mul_of_pos_left Q zp))
      hv.2 (Nat.coprime_mul_iff_left.mpr ⟨hck.2, hpt.pow_left e⟩) hrest hpair.2 hfit
      _ (hS.trans hmass) _ _ grow
    · calc
        cap ≤ k*Q*(M^(t.length-1)*M) := by rwa [← pow_succ, Nat.sub_add_cancel hlen]
        _ ≤ k*Q*(M^(t.length-1)*(p^e*p^e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mzz)
        _ = _ := by ring
    · have w := widthMult small hL zp
      rw [← Nat.mul_assoc] at w
      omega
    · have w := widthMult large hL zp
      have v := Nat.mul_le_mul_left b hsc
      rw [Nat.mul_left_comm b] at v
      rw [Nat.mul_comm (p^e) k] at w
      omega

/-- A covered complete factorization is pseudoperfect when the excess is a
positive multiple of the seed's common divisor. -/
theorem pseudoOfTailCover {k u L : ℕ} (hk : 0 < k) (hu : 0 < u) (hc : k.Coprime u)
    (hLk : L ≤ k) (hgcd : L ≤ Nat.gcd (2*k) (sigma 1 k))
    (hab : 2*(k*u) < sigma 1 (k*u))
    (cover : Cover (k*u).properDivisors L ((k*u).properDivisors.sum id - L)) :
    (k*u).Pseudoperfect := by
  have hd₁ : Nat.gcd (2*k) (sigma 1 k) ∣ sigma 1 (k*u) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have hd₂ : Nat.gcd (2*k) (sigma 1 k) ∣ 2*(k*u) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  have hE := hgcd.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_sub hd₁ hd₂))
  rw [uniformProperSum (k*u)] at hE hab
  obtain ⟨T,hT,hv⟩ := cover (k*u) (hLk.trans (Nat.le_mul_of_pos_right _ hu)) (by omega)
  exact ⟨Nat.mul_pos hk hu, T, hT, hv⟩

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven

namespace OMA.WeirdTwelve

/-- Every positive multiple of G below L occurs as a subset sum at the seed. -/
def SmallMultiples (k L G : ℕ) : Prop :=
  ∀ E, 0 < E → E < L → G ∣ E → ∃ T ⊆ k.properDivisors, T.sum id = E

theorem SmallMultiples.of_le {k L G : ℕ} (h : L ≤ G) : SmallMultiples k L G := by
  intro E hp hl hd
  exact False.elim (by have := Nat.le_of_dvd hp hd; omega)

private theorem properMono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro x hx
  obtain ⟨hd, hl⟩ := Nat.mem_properDivisors.mp hx
  exact Nat.mem_properDivisors.mpr ⟨hd.trans h, hl.trans_le (Nat.le_of_dvd hn h)⟩

theorem SmallMultiples.promote {m k L G H : ℕ} (h : SmallMultiples m L G)
    (hm : m ∣ k) (hk : 0 < k) (hg : G ∣ H) : SmallMultiples k L H := by
  intro E hp hl hd
  obtain ⟨T, hs, he⟩ := h E hp hl (hg.trans hd)
  exact ⟨T, hs.trans (properMono hm hk), he⟩

/-- The low excess witness supplements the middle cover without any restriction on G. -/
theorem pseudoOfSmallMultiples {k n L G : ℕ} (hn : 0 < n) (hkn : k ∣ n)
    (hl : L ≤ n) (hab : 2*n < sigma 1 n)
    (hmod : G ∣ sigma 1 n - 2*n)
    (low : SmallMultiples k L G)
    (cover : Cover n.properDivisors L (n.properDivisors.sum id - L)) :
    n.Pseudoperfect := by
  let E := sigma 1 n - 2*n
  have sig : sigma 1 n = 2*n+E := by dsimp [E]; omega
  by_cases he : E < L
  · obtain ⟨T,hT,hv⟩ := low E (Nat.sub_pos_of_lt hab) he hmod
    apply pseudoOfExcessCover (D := k.properDivisors) (L := E) (H := E) hn
      (properMono hkn hn) _ sig le_rfl le_rfl
    intro z hz hz'
    exact ⟨T, hT, by omega⟩
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sig
    change n.properDivisors.sum id + n = 2*n + E at sig
    obtain ⟨T,hT,hv⟩ := cover n hl (by omega)
    exact ⟨hn,T,hT,hv⟩

/-- Factors known to divide the cofactor u and its divisor sum can both
strengthen the modulus. Set both to 1 to recover gcd(2*k, sigma 1 k). -/
theorem pseudoOfTailCoverWithProfile {k u L A B : ℕ}
    (hk : 0 < k) (hu : 0 < u) (hc : k.Coprime u) (hl : L ≤ k)
    (hA : A ∣ u) (hB : B ∣ sigma 1 u)
    (hab : 2*(k*u) < sigma 1 (k*u))
    (low : SmallMultiples k L (Nat.gcd (2*k*A) (sigma 1 k*B)))
    (cover : Cover (k*u).properDivisors L ((k*u).properDivisors.sum id-L)) :
    (k*u).Pseudoperfect := by
  let G := Nat.gcd (2*k*A) (sigma 1 k*B)
  have hd : G ∣ sigma 1 (k*u) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    exact (Nat.gcd_dvd_right ..).trans (Nat.mul_dvd_mul dvd_rfl hB)
  have hn : G ∣ 2*(k*u) := by
    rw [← Nat.mul_assoc]
    exact (Nat.gcd_dvd_left ..).trans (Nat.mul_dvd_mul dvd_rfl hA)
  exact pseudoOfSmallMultiples (Nat.mul_pos hk hu) (dvd_mul_right _ _)
    (hl.trans (Nat.le_mul_of_pos_right k hu)) hab (Nat.dvd_sub hd hn) low cover

/-- The bit at index E records a subset sum E. Only indices below L are retained. -/
def lowSubsetBits (L : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let bits := lowSubsetBits L ds
    if L ≤ d then bits else (bits ||| (bits <<< d)) % (2^L)

private theorem lowSubsetBits_sound {ds : List ℕ} {L z : ℕ} (hd : ds.Nodup)
    (hz : (lowSubsetBits L ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hd
    have old (h : (lowSubsetBits L ds).testBit z = true) : ∃ T ⊆ (d::ds).toFinset, T.sum id = z := by
      obtain ⟨T,hT,hv⟩ := ih hnd h
      exact ⟨T,hT.trans (by simp),hv⟩
    rw [lowSubsetBits] at hz
    split at hz
    · exact old hz
    · simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hz
      rcases hz.2 with h | ⟨hle,h⟩
      · exact old h
      · obtain ⟨T,hT,hv⟩ := ih hnd h
        have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hT h))
        refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hT, ?_⟩
        rw [Finset.sum_insert hf, id_eq, hv]
        omega

def smallMultiplesOK (L G bits : ℕ) : Bool :=
  (List.range L).all (fun E => E == 0 || E%G != 0 || bits.testBit E)

theorem smallMultiplesOK_sound {k L G : ℕ} {ds : List ℕ}
    (hd : ds.Nodup) (hs : ds.toFinset ⊆ k.properDivisors)
    (ok : smallMultiplesOK L G (lowSubsetBits L ds) = true) :
    SmallMultiples k L G := by
  intro E hp hL hG
  have h := List.all_eq_true.mp ok E (List.mem_range.mpr hL)
  have bit : (lowSubsetBits L ds).testBit E = true := by simpa [hp.ne', Nat.mod_eq_zero_of_dvd hG] using h
  obtain ⟨T,hT,hv⟩ := lowSubsetBits_sound hd bit
  exact ⟨T,hT.trans hs,hv⟩

private theorem lowGeomSucc (p i : ℕ) : geom p (i+1) = geom p i*p + 1 := by
  unfold geom
  rw [geom_sum_succ, Nat.mul_comm p]

/-- A tail prime in residue class -1 with odd exponent contributes its successor
to the divisor sum, including every small prime factor of that successor. -/
theorem succDvdGeomOdd {p e : ℕ} (he : Odd e) : p+1 ∣ geom p e := by
  obtain ⟨j, rfl⟩ := he
  induction j with
  | zero => simp [geom, Finset.sum_range_succ, Nat.add_comm]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1+1)+1 by omega, lowGeomSucc, lowGeomSucc]
    rw [show (geom p (2*j+1)*p+1)*p+1 = geom p (2*j+1)*(p*p)+(p+1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

theorem sigmaTailOddFactor {fs : List (ℕ×ℕ)} {p e B : ℕ} (hv : factValid fs = true)
    (hm : (p,e) ∈ fs) (he : Odd e) (hB : B ∣ p+1) : B ∣ sigma 1 (factValue fs) := by
  rw [sigmaFact fs hv]
  have h := hB.trans (succDvdGeomOdd he)
  clear hv
  induction fs with
  | nil => simp at hm
  | cons a t ih =>
    obtain ⟨q,f⟩ := a
    rcases List.mem_cons.mp hm with ha | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (ih hm) _

end OMA.WeirdTwelve

/- Detect empty intervals for the remaining factor product at small abundance excess. -/

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

def hasMultiple (g m : ℕ) (v : ℤ) (e low high : ℕ) : Bool :=
  let t := (e:ℤ)*v
  decide (((g:ℤ)*low+t-1)/(m:ℤ) < ((g:ℤ)*high+t)/(m:ℤ))

theorem hasMultiple_of_dvd {a m e x low high : ℕ} (hm : 0 < m)
    (hlo : low ≤ x) (hhi : x ≤ high) (div : m ∣ a*x+e) :
    hasMultiple (a.gcd m) m (a.gcdA m) e low high = true := by
  obtain ⟨y,hy⟩ := div
  let g := a.gcd m
  let u := a.gcdA m
  let v := a.gcdB m
  have GB : (g:ℤ) = a*u + m*v := Nat.gcd_eq_gcd_ab a m
  have G0 : (0:ℤ) ≤ g := by positivity
  have M0 : (0:ℤ) < m := by exact_mod_cast hm
  have XY : (a:ℤ)*x+e = m*y := by exact_mod_cast hy
  let z := (y:ℤ)*u + v*x
  have mult : (g:ℤ)*x + e*u = z*m := by
    calc
      (g:ℤ)*x + e*u = ((a:ℤ)*x+e)*u + (m:ℤ)*v*x := by rw [GB]; ring
      _ = z*m := by rw [XY]; dsimp [z]; ring
  have lo := mul_le_mul_of_nonneg_left (show (low:ℤ) ≤ x by exact_mod_cast hlo) G0
  have hi := mul_le_mul_of_nonneg_left (show (x:ℤ) ≤ high by exact_mod_cast hhi) G0
  apply decide_eq_true
  exact lt_of_lt_of_le ((Int.ediv_lt_iff_lt_mul M0).mpr (show (g:ℤ)*low+e*u-1 < z*m by omega))
    ((Int.le_ediv_iff_mul_le M0).mpr (show z*m ≤ (g:ℤ)*high+e*u by omega))

theorem excessHasMultiple {k u : ℕ}
    {e low high M : ℕ} (hM : 0 < M) (hd : M ∣ sigma 1 (k*u))
    (eq : 2*k*u+e = sigma 1 (k*u)) (lo : low ≤ u) (hi : u ≤ high) :
    hasMultiple ((2*k).gcd M) M ((2*k).gcdA M) e low high = true := by
  exact hasMultiple_of_dvd hM lo hi (eq ▸ hd)

end OMA.WeirdTwelve

/- Combine admissible residue windows with checked low subset sums. -/
open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

def windowCoverOK (k M L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd M
  let v := (2*k).gcdA M
  (List.range L).all fun e =>
    decide (e=0) || bits.testBit e || decide (¬g∣e) || !(hasMultiple g M v e lo hi)

theorem windowCoverOK_sound {k u M L bits lo hi : ℕ} (hk : 0<k) (hu : 0<u)
    (positive : 0<M) (hM : M ∣ sigma 1 (k*u)) (hl : lo ≤ u) (hh : u ≤ hi)
    (hL : L ≤ k*u) (ab : 2*(k*u) < sigma 1 (k*u))
    (low : ∀ e < L, bits.testBit e = true → ∃ T ⊆ (k*u).properDivisors, T.sum id = e)
    (mid : Cover (k*u).properDivisors L ((k*u).properDivisors.sum id-L))
    (check : windowCoverOK k M L bits lo hi = true) : (k*u).Pseudoperfect := by
  let n := k*u
  let E := sigma 1 n - 2*n
  have hn : 0<n := Nat.mul_pos hk hu
  have pos : 0<E := Nat.sub_pos_of_lt ab
  have eq : 2*n+E=sigma 1 n := by dsimp [E,n]; omega
  by_cases he : E<L
  · have test := List.all_eq_true.mp check E (List.mem_range.mpr he)
    have dvd1 : (2*k).gcd M ∣ sigma 1 n := (Nat.gcd_dvd_right ..).trans hM
    have dvd2 : (2*k).gcd M ∣ 2*n := by
      dsimp [n]
      rw [←Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    have hd : (2*k).gcd M ∣ E := Nat.dvd_sub dvd1 dvd2
    have e2 : 2*k*u+E=sigma 1 (k*u) := by simpa only [n,Nat.mul_assoc] using eq
    have test' := excessHasMultiple positive hM e2 hl hh
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
    have bit : bits.testBit E = true := by
      rcases test with ((z | t) | d) | w
      · omega
      · exact t
      · exact (d hd).elim
      · simp [test'] at w
    obtain ⟨T,hT,hE⟩ := low E he bit
    apply pseudoOfExcessCover (D:=n.properDivisors) (L:=E) (H:=E) hn (by rfl) _ eq.symm le_rfl le_rfl
    intro z hz hz'
    exact ⟨T,hT,by omega⟩
  · rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
    change 2*n+E=n.properDivisors.sum id+n at eq
    obtain ⟨T,hT,hv⟩ := mid n hL (show n ≤ n.properDivisors.sum id-L by omega)
    exact ⟨hn,T,hT,hv⟩

end OMA.WeirdTwelve

/- A finite collection of possible low excesses handles a whole subtree. -/
open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

def lowWindows (k s L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd s
  let v := (2*k).gcdA s
  decide (L ≤ g) || (List.range ((L-1)/g)).all fun i =>
    let e := g*(i+1)
    bits.testBit e || !(hasMultiple g s v e lo hi)

private theorem lowWindows_sound {k s L bits lo hi : ℕ} (hk : 0<k)
    (ok : lowWindows k s L bits lo hi = true) :
    windowCoverOK k s L bits lo hi = true := by
  let g := (2*k).gcd s
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by decide) hk)
  unfold windowCoverOK
  apply List.all_eq_true.mpr
  intro e he
  have elt := List.mem_range.mp he
  by_cases ez : e=0
  · simp [ez]
  by_cases div : g ∣ e
  · have le := Nat.le_of_dvd (show 0<e by omega) div
    simp only [lowWindows,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with large | yes
    · change L≤g at large
      omega
    · obtain ⟨j,rfl⟩ := div
      have jp : 0<j := by by_contra! hj; simp [show j=0 by omega] at ez
      have jle : j ≤ (L-1)/g := (Nat.le_div_iff_mul_le gpos).mpr (by simpa only [Nat.mul_comm j g] using (show g*j ≤ L-1 by omega))
      have t := List.all_eq_true.mp yes (j-1) (List.mem_range.mpr (show j-1 < (L-1)/g by omega))
      rw [show j-1+1=j by omega,Bool.or_eq_true] at t
      change (decide (g*j=0) || bits.testBit (g*j) || decide (¬g ∣ g*j) || !hasMultiple g s ((2*k).gcdA s) (g*j) lo hi)=true
      rcases t with bit | empty
      · change bits.testBit (g*j) = true at bit
        rw [bit]
        simp
      · change (!hasMultiple g s ((2*k).gcdA s) (g*j) lo hi)=true at empty
        rw [Bool.or_eq_true]
        exact Or.inr empty
  · change (decide (e=0) || bits.testBit e || decide (¬g∣e) || !hasMultiple g s ((2*k).gcdA s) e lo hi)=true
    simp [div]

def stopOK (bits : ℕ → ℕ → ℕ) (k s L b remaining lo : ℕ) : Bool :=
  let S := s-k
  let Q := (S+1-2*L)/L
  let M := min Q (b*b)
  decide (0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*M^(remaining-1)) &&
    lowWindows k s L (bits k L) lo ((10^21-1)/k)

theorem stopOK_sound {bits : ℕ → ℕ → ℕ} {k s L b lo : ℕ} {fs : List (ℕ×ℕ)}
    (hk : 0<k) (hs : sigma 1 k = s) (hv : factValid fs = true) (cp : k.Coprime (factValue fs))
    (pos : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2) (ordered : fs.Pairwise (fun p q => p.1 ≤ q.1))
    (size : k*factValue fs < 10^21) (lowBound : lo ≤ factValue fs)
    (ab : 2*(k*factValue fs) < sigma 1 (k*factValue fs))
    (hL : L ≤ k*factValue fs)
    (middle : Cover k.properDivisors L (k.properDivisors.sum id-L))
    (low : ∀ e < L, (bits k L).testBit e = true →
      ∃ T ⊆ (k*factValue fs).properDivisors, T.sum id=e)
    (ok : stopOK bits k s L b fs.length lo = true) : (k*factValue fs).Pseudoperfect := by
  simp only [stopOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lpos,sLo,kLo,capLo⟩,win⟩ := ok
  have sig : k.properDivisors.sum id = s-k := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have qLo := Nat.div_mul_le_self (s-k+1-2*L) L
  have hsum : (s-k+1-2*L)/L*L+2*L ≤ k.properDivisors.sum id+1 := by omega
  have Qcover := tailCoverUniform hk lpos (min_le_left _ _) (min_le_right _ _)
    hv cp pos ordered size capLo (sig ▸ sLo) hsum (sig ▸ kLo) middle
  have hpos : 0<factValue fs := by
    by_contra! bad
    have hz : factValue fs=0 := by omega
    simp [hz] at ab
  have spos : 0<s := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have dvd : s ∣ sigma 1 (k*factValue fs) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cp,hs]
    exact dvd_mul_right _ _
  have hhi : factValue fs ≤ (10^21-1)/k :=
    (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  exact windowCoverOK_sound hk hpos spos dvd lowBound hhi hL ab low Qcover (lowWindows_sound hk win)

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

def BitWitnesses (A : Finset ℕ) (L bits : ℕ) : Prop :=
  ∀ z < L, bits.testBit z = true → ∃ T ⊆ A, T.sum id = z

def addLowBits (L bits : ℕ) : List ℕ → ℕ
  | [] => bits
  | d :: ds =>
    let b := addLowBits L bits ds
    (b ||| (b <<< d)) % (2^L)

theorem addLowBits_sound {A : Finset ℕ} {L bits : ℕ} {ds : List ℕ}
    (hold : BitWitnesses A L bits) (hnd : ds.Nodup)
    (hfresh : ∀ d ∈ ds, d ∉ A) :
    BitWitnesses (A ∪ ds.toFinset) L (addLowBits L bits ds) := by
  induction ds with
  | nil => simpa [addLowBits] using hold
  | cons d ds ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    have prev := ih htail (fun x hx => hfresh x (by simp [hx]))
    intro z hz hbit
    simp only [addLowBits,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hbit
    have sub : A ∪ ds.toFinset ⊆ A ∪ (d::ds).toFinset :=
      Finset.union_subset_union_right (by simp)
    rcases hbit.2 with h | ⟨hle,h⟩
    · obtain ⟨T,hT,hsum⟩ := prev z hz h
      exact ⟨T,hT.trans sub,hsum⟩
    · obtain ⟨T,hT,hsum⟩ := prev (z-d) (by omega) h
      have hnot' : d ∉ T := fun hx => by
        rcases Finset.mem_union.mp (hT hx) with ha | hb
        · exact hfresh d (by simp) ha
        · exact hnot (List.mem_toFinset.mp hb)
      refine ⟨insert d T,Finset.insert_subset (by simp) (hT.trans sub),?_⟩
      rw [Finset.sum_insert hnot',id_eq,hsum]
      omega

/-- Low subset sums of the actual divisors of a numerical prefix. -/
def prefixBits (k L : ℕ) : ℕ :=
  addLowBits L 1 ((List.range L).filter fun d => d != 0 && k%d == 0)

theorem prefixBits_witnesses {k L : ℕ} (hk : 0<k) :
    BitWitnesses k.divisors L (prefixBits k L) := by
  let ds := (List.range L).filter fun d => d != 0 && k%d == 0
  have h0 : BitWitnesses ∅ L 1 := by
    intro z _ hz
    obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅,by simp,by simp⟩
  have h := addLowBits_sound (ds:=ds) h0 (List.nodup_range.filter _) (by simp)
  intro z hz hb
  obtain ⟨T,hT,hz'⟩ := h z hz hb
  refine ⟨T,hT.trans ?_,hz'⟩
  simp only [Finset.empty_union]
  intro x hx
  obtain ⟨_,hdiv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true,beq_iff_eq] at hdiv
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdiv.2,hk.ne'⟩

theorem bitWitnesses_promote {k n L bits : ℕ} (hk : k ∣ n) (hl : L ≤ n)
    (w : BitWitnesses k.divisors L bits) :
    ∀ z < L, bits.testBit z = true → ∃ T ⊆ n.properDivisors, T.sum id = z := by
  intro z hz h
  obtain ⟨T,hT,hsum⟩ := w z hz h
  refine ⟨T,?_,hsum⟩
  intro d hd
  have hm : d ≤ T.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hd
  rw [hsum] at hm
  exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hT hd)).1.trans hk,
    hm.trans_lt (hz.trans_le hl)⟩

theorem prefixBits_sound {k u L : ℕ} (hk : 0<k) (hL : L ≤ k*u) :
    ∀ z < L, (prefixBits k L).testBit z = true →
      ∃ T ⊆ (k*u).properDivisors, T.sum id = z :=
  bitWitnesses_promote (dvd_mul_right k u) hL (prefixBits_witnesses hk)

end OMA.WeirdTwelve

/- Apply the uniform-interval cutoff to an actual prime-power factorization. -/
open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

theorem stopActual {n L lo b : ℕ} {pre tail : List (ℕ×ℕ)} (a : Actual n (pre++tail))
    (hs : n<10^21) (ht : tail ≠ []) (bh : ∀ x ∈ tail, b ≤ x.1) (hlo : lo ≤ factValue tail)
    (cov : 0<L → GrowCover (factValue pre) L)
    (ok : stopOK prefixBits (factValue pre) (factSigma pre) L b tail.length lo = true) : n.Pseudoperfect := by
  obtain ⟨vp,vt,cp⟩ := factValid_append_split a.valid
  have hk := factValue_pos_of_valid vp
  have htpos := factValue_pos_of_valid vt
  have sg := sigmaFact pre vp
  have val := a.value
  rw [factValue_append_factors] at val
  have pp : ∀ x ∈ tail, b ≤ x.1 ∧ 1 ≤ x.2 :=
    fun x hx => ⟨bh x hx,(a.factors x (List.mem_append_right pre hx)).2.2⟩
  have st := (List.pairwise_append.mp a.sorted).2.1
  have ord := st.imp (fun h => Nat.le_of_lt h)
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have j := a.abundant
    unfold Nat.Abundant at j
    omega
  have input := ok
  simp only [stopOK,Bool.and_eq_true,decide_eq_true_eq] at input
  have lp := input.1.1
  have sLo := input.1.2.1
  have defic := a.deficientPrefix ht
  have lower : L ≤ factValue pre := by omega
  have lower' := lower.trans (Nat.le_mul_of_pos_right _ htpos)
  rw [← val] at hs ab ⊢
  exact stopOK_sound hk sg vt cp pp ord hs hlo ab lower' (cov lp)
    (prefixBits_sound hk lower') ok

end OMA.WeirdTwelve

namespace OMA.WeirdTwelve
open OMA.WeirdSeven OMA.WeirdSeven.H3

def StopSound12 (stop : StopTest12) : Prop :=
  ∀ {n L u b} {pre tail : List (ℕ × ℕ)}, Actual n (pre++tail) → n<10^21 → tail≠[] →
    (∀ x∈tail, b ≤ x.1) → u ≤ factValue tail → (0<L → GrowCover (factValue pre) L) →
    stop (factValue pre) (factSigma pre) L b tail.length u = true → n.Pseudoperfect

theorem guardActual {stop : StopTest12} (good : StopSound12 stop) {n L lo v : ℕ}
    {ps : List ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (cap : n<10^21) (nt : tail ≠ []) (A : Atlas lo v ps) (lp : 2≤lo)
    (floors : ∀ a∈tail, lo≤a.1) (cov : 0<L → GrowCover (factValue pre) L)
    (ok : guarded12 stop v tail.length (factValue pre) (factSigma pre) L ps = true) :
    n.Pseudoperfect := by
  rcases guarded12_cases ok with bad | bad | ⟨_,st⟩
  · exact (Nat.not_le_of_lt (f.deficientPrefix nt) bad).elim
  · rw [f.cut12_false cap A lp floors] at bad
    contradiction
  · exact good f cap nt (fun a h => A.head_le (f.factors a (List.mem_append_right _ h)).1 (floors a h))
      (f.minRest_le A lp floors) cov st

def StepSound12 (seed repair : SeedLookup) : Prop :=
  ∀ {pre : List (ℕ×ℕ)} {p e L},
    factValid (pre++[(p,e)]) = true → (∀ a∈pre++[(p,e)], 0<a.2) →
    (0<L → GrowCover (factValue pre) L) →
    let W := coverStep seed repair pre (factValue pre) (factSigma pre) L p e
    0<W → GrowCover (factValue (pre++[(p,e)])) W

theorem dfsActual {stop : StopTest12} {seed repair : SeedLookup}
    (good : StopSound12 stop) (step : StepSound12 seed repair) {n v : ℕ} (cap : n<10^21)
    (r : ℕ) {pre tail : List (ℕ × ℕ)} {lo L : ℕ} {ps : List ℕ}
    (len : tail.length = r) (f : Actual n (pre++tail)) (A : Atlas lo v ps) (lp : 2≤lo)
    (floors : ∀ a∈tail, lo≤a.1) (cov : 0<L → GrowCover (factValue pre) L)
    (ok : dfs12 stop seed repair v r pre (factValue pre) (factSigma pre) L ps = true) :
    n.Pseudoperfect := by
  induction r using Nat.strong_induction_on generalizing pre tail lo L ps with
  | h r ih =>
    cases r with
    | zero => simp [dfs12] at ok
    | succ r =>
      have nt : tail ≠ [] := by intro h; simp [h] at len
      cases r with
      | zero => exact guardActual good f cap nt A lp floors cov (by simpa [len,dfs12] using ok)
      | succ j =>
        rcases dfs12_cases ok with guard | check
        · exact guardActual good f cap nt A lp floors cov (by simpa [len] using guard)
        · cases tail with
          | nil => contradiction
          | cons a t =>
            obtain ⟨p,e⟩ := a
            have len' : t.length = j+1 := by simpa using len
            have nt' : t ≠ [] := by intro z; simp [z] at len'
            rw [←len'] at check
            obtain ⟨post,at',ok'⟩ := f.primes12_extract cap nt' A lp (floors (p,e) (.head _)) check
            let pre' := pre ++ [(p,e)]
            have f' : Actual n (pre'++t) := by simpa [pre'] using f
            have vp := (factValid_append_split f'.valid).1
            have exps : ∀ a∈pre', 0<a.2 := fun a ha => (f'.factors a (List.mem_append_left t ha)).2.2
            have cov' := step vp exps cov
            have lt' := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1
            have fp := (f.factors (p,e) (List.mem_append_right pre (.head _))).1
            apply ih (j+1) (by omega) len' f' at' (by have := fp.two_le; omega)
              (fun a ha => lt' a ha) cov'
            simpa [pre',factValue_append_factors,factSigma_append,factValue,factSigma,len'] using ok'

end OMA.WeirdTwelve

/- Apply the fifteen initial-exponent certificates to a twelve-prime primitive abundant integer. -/

namespace OMA.WeirdTwelve
open OMA.WeirdSeven OMA.WeirdSeven.H3

private theorem rootGeom (q e : ℕ) : geomExec q e = geom q e := by
  induction e with
  | zero => simp [geomExec,geom]
  | succ e ih =>
    rw [geomExec,ih]
    unfold geom
    rw [geom_sum_succ (n := e+1),Nat.mul_comm q]

def rootRow12 (stop : StopTest12) (seed repair : SeedLookup) (e : ℕ) : Bool :=
  dfs12 stop seed repair 1300 11 [(3,e)] (3^e) (geomExec 3 e) 0 primeAtlas

def RootTable12 (stop : StopTest12) (seed repair : SeedLookup) : Prop :=
  ∀ e, 1 ≤ e → e ≤ 15 → rootRow12 stop seed repair e = true

theorem stepSoundOfLookups {seed repair : SeedLookup}
    (hs : SeedLookupSound seed) (hr : SeedLookupSound repair) : StepSound12 seed repair := by
  intro pre p e L hv he cov
  apply coverStep_sound hs hr hv (he (p,e) (by simp))
  by_cases h : L = 0
  · exact Or.inl h
  · exact Or.inr (cov (by omega))

theorem rootActual12 {stop : StopTest12} {seed repair : SeedLookup}
    (good : StopSound12 stop) (step : StepSound12 seed repair)
    (table : RootTable12 stop seed repair) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H3 := by
  intro n cap odd ab prim h3 card
  obtain ⟨e,tail,_,ht,f⟩ := twelveFactorization odd ab prim h3 card
  obtain ⟨he,he'⟩ := f.initialExponent cap ht
  have low (a) (ha : a ∈ tail) : 4 ≤ a.1 := (List.pairwise_cons.mp f.sorted).1 a ha
  have row := table e he he'
  apply dfsActual (pre := [(3,e)]) (L := 0) good step cap 11 ht f primeAtlasFull (by decide) low (by omega)
  simpa only [rootRow12,rootGeom,factValue,factSigma,mul_one] using row

end OMA.WeirdTwelve

namespace OMA.WeirdTwelve

/-- The first Bézout coefficient, using a structural recursion counter. -/
def coefficient12 : ℕ → ℕ → ℕ → ℤ → ℤ → Option ℤ
  | 0, _, _, _, _ => none
  | _+1, 0, _, _, a' => some a'
  | fuel+1, r+1, r', a, a' =>
    coefficient12 fuel (r'%(r+1)) (r+1) (a' - (r'/(r+1):ℕ)*a) a

theorem coefficient12_spec {fuel r r' : ℕ} {a a' c : ℤ}
    (h : coefficient12 fuel r r' a a' = some c) (b b' : ℤ) :
    c = (Nat.xgcdAux r a b r' a' b').2.1 := by
  induction fuel generalizing r r' a a' b b' with
  | zero => simp [coefficient12] at h
  | succ fuel ih =>
    cases r with
    | zero => simpa [coefficient12, Nat.xgcd_zero_left, eq_comm] using h
    | succ r =>
      rw [Nat.xgcdAux_rec (Nat.succ_pos r)]
      exact ih h _ _

def fastGcdA12 (x y : ℕ) : ℤ :=
  (coefficient12 128 x y 1 0).getD (x.gcdA y)

theorem fastGcdA12_eq (x y : ℕ) : fastGcdA12 x y = x.gcdA y := by
  unfold fastGcdA12
  cases h : coefficient12 128 x y 1 0 with
  | none => rfl
  | some c => exact coefficient12_spec h 0 1

def lowFast12 (k s L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd s
  let v := fastGcdA12 (2*k) s
  decide (L ≤ g) || (List.range ((L-1)/g)).all fun i =>
    let e := g*(i+1)
    bits.testBit e || !(hasMultiple g s v e lo hi)

theorem lowFast12_eq (k s L bits lo hi : ℕ) :
    lowFast12 k s L bits lo hi = lowWindows k s L bits lo hi := by
  simp only [lowFast12, lowWindows, fastGcdA12_eq]

def fastStop12 (bits : ℕ → ℕ → ℕ) (k s L b remaining lo : ℕ) : Bool :=
  let S := s-k
  let Q := (S+1-2*L)/L
  let M := min Q (b*b)
  decide (0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*M^(remaining-1)) &&
    lowFast12 k s L (bits k L) lo ((10^21-1)/k)

theorem fastStop12_eq (bits : ℕ → ℕ → ℕ) (k s L b remaining lo : ℕ) :
    fastStop12 bits k s L b remaining lo = stopOK bits k s L b remaining lo := by
  simp only [fastStop12, stopOK, lowFast12_eq]

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

/-- Test the arithmetic progression of possible tail products for a fixed excess.
A window containing more than sixteen candidates stays open. -/
def probeWindow12 (accept : ℕ → Bool) (g m : ℕ) (v : ℤ) (e lo hi : ℕ) : Bool :=
  let t := (e : ℤ)*v
  let first := ((g:ℤ)*lo+t-1)/(m:ℤ)+1
  let last := ((g:ℤ)*hi+t)/(m:ℤ)
  if last < first then false else
    decide (15 < last-first) || (List.range ((last-first).toNat+1)).any fun i =>
      accept ((((first+(i:ℤ))*m-t)/(g:ℤ)).toNat)

theorem probeWindow12_actual {accept : ℕ → Bool} {a m e x lo hi : ℕ}
    (ha : 0<a) (hm : 0 < m) (hlo : lo≤x) (hhi : x≤hi) (hd : m ∣ a*x+e)
    (yes : accept x = true) :
    probeWindow12 accept (a.gcd m) m (fastGcdA12 a m) e lo hi = true := by
  rw [fastGcdA12_eq]
  obtain ⟨y,hy⟩ := hd
  let g := a.gcd m
  let u := a.gcdA m
  let v := a.gcdB m
  let z := (y:ℤ)*u + v*x
  let t := (e:ℤ)*u
  let first := ((g:ℤ)*lo+t-1)/(m:ℤ)+1
  let last := ((g:ℤ)*hi+t)/(m:ℤ)
  have gb : (g:ℤ) = a*u + m*v := Nat.gcd_eq_gcd_ab a m
  have gp : (0:ℤ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left m ha
  have mp : (0:ℤ) < m := by exact_mod_cast hm
  have xy : (a:ℤ)*x+e = m*y := by exact_mod_cast hy
  have mult : (g:ℤ)*x+t=z*m := by
    calc
      (g:ℤ)*x+t = ((a:ℤ)*x+e)*u+m*v*x := by dsimp [t]; rw [gb]; ring
      _ = z*m := by rw [xy]; dsimp [z]; ring
  have h1 := mul_le_mul_of_nonneg_left (show (lo:ℤ)≤x by exact_mod_cast hlo) gp.le
  have h2 := mul_le_mul_of_nonneg_left (show (x:ℤ)≤hi by exact_mod_cast hhi) gp.le
  have below : first ≤ z := by
    have h := (Int.ediv_lt_iff_lt_mul mp).mpr (show (g:ℤ)*lo+t-1<z*m by omega)
    dsimp [first]; omega
  have above : z ≤ last := (Int.le_ediv_iff_mul_le mp).mpr (by omega)
  change (if last < first then false else
    decide (15 < last-first) || (List.range ((last-first).toNat+1)).any fun i =>
      accept ((((first+(i:ℤ))*m-t)/(g:ℤ)).toNat)) = true
  rw [if_neg (by omega : ¬last < first), Bool.or_eq_true]
  apply Or.inr
  apply List.any_eq_true.mpr
  refine ⟨(z-first).toNat, List.mem_range.mpr (by omega), ?_⟩
  have idz : first+((z-first).toNat:ℤ)=z := by omega
  rw [idz, show z*(m:ℤ)-t=(g:ℤ)*x by omega, Int.mul_ediv_cancel_left _ gp.ne']
  simpa using yes

/-- Modular window bounds suffice on the low, unrepresented multiples of the gcd. -/
def probeLow12 (accept : ℕ → Bool) (k m L bits lo hi : ℕ) : Bool :=
  let g := (2*k).gcd m
  let v := fastGcdA12 (2*k) m
  decide (L ≤ g) || (List.range ((L-1)/g)).all fun i =>
    let e := g*(i+1)
    bits.testBit e || !(probeWindow12 accept g m v e lo hi)

theorem probeLow12_bit {accept : ℕ → Bool} {k m L bits lo hi x e : ℕ}
    (hk : 0<k) (hm : 0 < m) (hlo : lo≤x) (hhi : x≤hi) (he : 0<e) (hL : e<L)
    (hd : m ∣ (2*k)*x+e) (yes : accept x = true)
    (ok : probeLow12 accept k m L bits lo hi = true) : bits.testBit e = true := by
  let g := (2*k).gcd m
  have apos : 0<2*k := Nat.mul_pos (by decide) hk
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ apos
  have dv1 : g ∣ (2*k)*x+e := (Nat.gcd_dvd_right ..).trans hd
  have dv2 : g ∣ (2*k)*x := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) x
  have gd : g ∣ e := (Nat.dvd_add_right dv2).mp dv1
  have rel := Nat.le_of_dvd he gd
  simp only [probeLow12, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with large | entries
  · change L≤g at large
    omega
  obtain ⟨j,hj⟩ := gd
  have jpos : 0<j := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hj; omega
  have jle : j ≤ (L-1)/g := (Nat.le_div_iff_mul_le gp).mpr (by simpa [Nat.mul_comm j g] using (show g*j≤L-1 by omega))
  have use := List.all_eq_true.mp entries (j-1) (List.mem_range.mpr (show j-1<(L-1)/g by omega))
  change (bits.testBit (g*(j-1+1)) || !probeWindow12 accept g m (fastGcdA12 (2*k) m)
    (g*(j-1+1)) lo hi)=true at use
  rw [show j-1+1=j by omega, ←hj, probeWindow12_actual apos hm hlo hhi hd yes] at use
  simpa using use

/-- The modular divisor and the admissible product interval may be sharpened
independently of the lower prime bound used by the cover theorem. -/
def probeStop12 (accept : ℕ → Bool) (bits k s L b remaining lo hi m : ℕ) : Bool :=
  let S := s-k
  let Q := (S+1-2*L)/L
  let M := min Q (b*b)
  decide (0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*M^(remaining-1)) &&
    probeLow12 accept k m L bits lo hi

theorem probeStop12_sound {accept : ℕ → Bool} {bits k s L b lo hi m : ℕ}
    {fs : List (ℕ×ℕ)} (hk : 0<k) (hs : sigma 1 k=s) (hv : factValid fs=true)
    (cp : k.Coprime (factValue fs)) (pos : ∀ a ∈ fs, b ≤ a.1 ∧ 1 ≤ a.2)
    (ordered : fs.Pairwise (fun p q => p.1 ≤ q.1))
    (size : k*factValue fs < 10^21)
    (hlow : sigma 1 (k*factValue fs) < 2*(k*factValue fs)+L → lo ≤ factValue fs)
    (hhigh : factValue fs ≤ hi)
    (mpos : 0 < m) (md : m ∣ sigma 1 (k*factValue fs)) (yes : accept (factValue fs)=true)
    (ab : 2*(k*factValue fs) < sigma 1 (k*factValue fs)) (hL : L ≤ k*factValue fs)
    (middle : Cover k.properDivisors L (k.properDivisors.sum id-L))
    (low : ∀ e < L, bits.testBit e = true →
      ∃ T ⊆ (k*factValue fs).properDivisors, T.sum id=e)
    (ok : probeStop12 accept bits k s L b fs.length lo hi m = true) :
    (k*factValue fs).Pseudoperfect := by
  simp only [probeStop12,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lpos,sLo,kLo,capLo⟩,win⟩ := ok
  have sig : k.properDivisors.sum id=s-k := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; simp
  have qLo := Nat.div_mul_le_self (s-k+1-2*L) L
  have hsum : (s-k+1-2*L)/L*L+2*L ≤ k.properDivisors.sum id+1 := by omega
  have Qcover := tailCoverUniform hk lpos (min_le_left _ _) (min_le_right _ _)
    hv cp pos ordered size capLo (sig ▸ sLo) hsum (sig ▸ kLo) middle
  let n := k*factValue fs
  let E := sigma 1 n-2*n
  have hn : 0<n := Nat.mul_pos hk (factValue_pos_of_valid hv)
  have epos : 0<E := Nat.sub_pos_of_lt ab
  have eq : 2*n+E = sigma 1 n := by dsimp [n,E]; omega
  by_cases he : E<L
  · have div : m ∣ 2*k*factValue fs+E := by rwa [Nat.mul_assoc,eq]
    have close : sigma 1 n < 2*n+L := by omega
    have bit := probeLow12_bit hk mpos (hlow close) hhigh epos he div yes win
    obtain ⟨T,hT,hE⟩ := low E he bit
    apply pseudoOfExcessCover (D:=n.properDivisors) (L:=E) (H:=E) hn (by rfl) _ eq.symm le_rfl le_rfl
    intro z hz hz'
    exact ⟨T,hT,by omega⟩
  · rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
    change 2*n+E=n.properDivisors.sum id+n at eq
    obtain ⟨T,hT,ht⟩ := Qcover n hL (show n ≤ n.properDivisors.sum id-L by omega)
    exact ⟨hn,T,hT,ht⟩

end OMA.WeirdTwelve

open OMA.WeirdSeven

namespace OMA.WeirdTwelve

/-- Exclude a prefix using the primitive-abundance bound before modular arithmetic. -/
def stopAM12 (test : StopTest12) (k s L b remaining lo : ℕ) : Bool :=
  decide (1 < remaining ∧ 10^21*(2*k-s)^remaining ≤ k*(s*(remaining-1))^remaining)
    || test k s L b remaining lo

theorem stopAM12_actual {n b L lo : ℕ} {pre tail : List (ℕ×ℕ)}
    {test : StopTest12} (f : Actual n (pre++tail)) (size : n < 10^21)
    (ok : stopAM12 test (factValue pre) (factSigma pre) L b tail.length lo = true) :
    test (factValue pre) (factSigma pre) L b tail.length lo = true := by
  simp only [stopAM12, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨range,cut⟩ | checked
  · have h := f.prefixAM range
    exact False.elim ((not_le_of_gt h) ((Nat.mul_le_mul_right _ size.le).trans cut))
  · exact checked

end OMA.WeirdTwelve

open Finset ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

/-- The divisor sum contains u and all the distinct divisors u/p. -/
private theorem recipSigma (u : ℕ) (hp : 0<u) :
    (u:ℝ)*(1+∑ p ∈ u.primeFactors, (p:ℝ)⁻¹) ≤ sigma 1 u := by
  let f (p : ℕ) := u/p
  have eqn p (h : p ∈ u.primeFactors) : f p*p=u :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)
  have inj : Set.InjOn f (u.primeFactors : Set ℕ) := by
    intro p hp' q hq he
    have eq := eqn q hq
    rw [←he] at eq
    have ppos : 0<f p := by
      apply Nat.div_pos (Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactors hp')) (Nat.prime_of_mem_primeFactors hp').pos
    exact Nat.eq_of_mul_eq_mul_left ppos ((eqn p hp').trans eq.symm)
  have sub : u.primeFactors.image f ⊆ u.properDivisors := by
    intro x hx
    obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_properDivisors.mpr ⟨⟨p,(eqn p hm).symm⟩, Nat.div_lt_self hp (Nat.prime_of_mem_primeFactors hm).one_lt⟩
  have nn := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (fun _ ha _ hb eq => inj ha hb eq)] at nn
  have nh : u+∑ p ∈ u.primeFactors, u/p ≤ sigma 1 u := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ p ∈ u.primeFactors,u/p ≤ u.properDivisors.sum id at nn
    simp only [id_eq] at nn
    omega
  have rr := (Nat.cast_le (α:=ℝ)).mpr nh
  push_cast at rr
  rw [mul_add, mul_one, Finset.mul_sum]
  refine (le_of_eq (congrArg ((u:ℝ)+·) (Finset.sum_congr rfl ?_))).trans rr
  intro p hp'
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp') (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp').ne_zero)]
  rfl

def closeFloor12 (k s L r lo : ℕ) : ℕ :=
  max lo ((s*r*lo / ((2*k-s)*lo+L))^r)

theorem closeFloor12_le {k s L u lo : ℕ} (hu : 0<u) (hs : 0<s) (hlo : lo≤u)
    (hd : s ≤ 2*k) (hnear : s*sigma 1 u < 2*k*u+L) :
    closeFloor12 k s L u.primeFactors.card lo ≤ u := by
  unfold closeFloor12
  apply max_le hlo
  let q := s*u.primeFactors.card*lo / ((2*k-s)*lo+L)
  change q^u.primeFactors.card ≤ u
  by_cases hr : u.primeFactors.card=0
  · simpa [hr] using (show 1≤u by omega)
  by_cases hq : q=0
  · simp [hq,zero_pow hr]
  by_cases hl : lo=0
  · simp [q,hl] at hq
  have ur : (0:ℝ)<u := by exact_mod_cast hu
  have sr : (0:ℝ)<s := by exact_mod_cast hs
  have lr : (0:ℝ)<lo := by exact_mod_cast Nat.pos_of_ne_zero hl
  have qr : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
  let S := ∑ p ∈ u.primeFactors, (p:ℝ)⁻¹
  have sm := recipSigma u hu
  change (u:ℝ)*(1+S) ≤ _ at sm
  have near := (Nat.cast_lt (α:=ℝ)).mpr hnear
  push_cast at near
  let delta := (2*k-s : ℕ)
  have delt : (delta:ℝ)=2*(k:ℝ)-(s:ℝ) := by simp [delta,Nat.cast_sub hd]
  have cut : (s:ℝ)*u*S < (delta:ℝ)*u + L := by
    have h := (mul_le_mul_of_nonneg_left sm sr.le).trans_lt near
    rw [delt]
    linarith only [h]
  have window : ((s:ℝ)*lo)*S < delta*lo + (L:ℝ) := by
    apply lt_of_mul_lt_mul_right (a:= (u:ℝ))
    have le : (lo:ℝ)*L ≤ (u:ℝ)*L := by gcongr
    nlinarith only [mul_lt_mul_of_pos_left cut lr,le]
    exact ur.le
  have floor_nat : q*(delta*lo+L) ≤ s*u.primeFactors.card*lo := Nat.div_mul_le_self _ _
  have floor := (Nat.cast_le (α:=ℝ)).mpr floor_nat
  push_cast at floor
  have hsum : (q:ℝ)*S < u.primeFactors.card := by
    apply lt_of_mul_lt_mul_right (a:= (s:ℝ)*lo)
    nlinarith only [(mul_lt_mul_of_pos_left window qr).trans_le floor]
    exact (mul_pos sr lr).le
  have logarithm := Finset.sum_le_sum (s:=u.primeFactors) (fun p hp =>
    Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)/p from div_pos qr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)))
  rw [Finset.sum_sub_distrib] at logarithm
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,←Finset.mul_sum] at logarithm
  have hp' : 0 < ∏ p ∈ u.primeFactors,(p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have lneg : Real.log (∏ p ∈ u.primeFactors,(q:ℝ)/p) < 0 := by
    rw [Real.log_prod (fun p hp => (div_pos qr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)).ne')]
    simpa only [div_eq_mul_inv] using (lt_of_le_of_lt logarithm (sub_neg.mpr hsum))
  have hpLt : (∏ p ∈ u.primeFactors,(q:ℝ)/p)<1 := by
    by_contra! HH
    exact lneg.not_ge (Real.log_nonneg HH)
  rw [Finset.prod_div_distrib,Finset.prod_const,div_lt_iff₀ hp',one_mul] at hpLt
  have tail : q^u.primeFactors.card ≤ ∏ p ∈ u.primeFactors,p := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    simpa only [Nat.cast_pow,Nat.cast_prod] using hpLt.le
  exact tail.trans (Nat.le_of_dvd hu u.prod_primeFactors_dvd)

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

def nearStop12 (stop : StopTest12) (k s L b r lo : ℕ) : Bool :=
  stop k s L b r (closeFloor12 k s L r lo)

def MiddleTest12 (stop : StopTest12) : Prop :=
  ∀ k s L b r lo, stop k s L b r lo=true →
    let S := s-k
    let Q := (S+1-2*L)/L
    0<L ∧ 2*L≤S ∧ k+2*L≤b*S+1 ∧ 10^21≤k*Q*(min Q (b*b))^(r-1)

theorem nearStop12_sound {stop : StopTest12} (good : StopSound12 stop) (midTest : MiddleTest12 stop) :
    StopSound12 (nearStop12 stop) := by
  intro n L lo b pre tail f cap nt floors hl cov ok
  let k := factValue pre
  let s := factSigma pre
  let u := factValue tail
  have vv := f.value
  rw [factValue_append_factors] at vv
  change k*u=n at vv
  have ⟨vp,vt,cp⟩ := factValid_append_split f.valid
  have hk : 0<k := factValue_pos_of_valid vp
  have hu : 0<u := factValue_pos_of_valid vt
  have hs : sigma 1 k = s := sigmaFact pre vp
  have defic : s<2*k := f.deficientPrefix nt
  have sumk : k.properDivisors.sum id = s-k := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have pps : ∀ a ∈ tail, a.1.Prime ∧ 0<a.2 :=
    fun a ha => ⟨(f.factors a (List.mem_append_right pre ha)).1,(f.factors a (List.mem_append_right pre ha)).2.2⟩
  have st := (List.pairwise_append.mp f.sorted).2.1
  have hnd : (tail.map Prod.fst).Nodup := by
    apply List.Pairwise.imp (fun {a b : ℕ} => Nat.ne_of_lt)
    simpa [List.pairwise_map] using st
  have card : u.primeFactors.card=tail.length := by
    rw [show u.primeFactors=(tail.map Prod.fst).toFinset from factorSupport pps,List.toFinset_card_of_nodup hnd,List.length_map]
  have hmul : sigma 1 n=s*sigma 1 u := by
    rw [←vv,isMultiplicative_sigma.map_mul_of_coprime cp,hs]
  have sn : 0<s := by
    rw [←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  change stop k s L b tail.length (closeFloor12 k s L tail.length lo)=true at ok
  by_cases near : s*sigma 1 u < 2*k*u+L
  · have lem := closeFloor12_le hu sn hl defic.le near
    rw [card] at lem
    exact good f cap nt floors lem cov ok
  · obtain ⟨lp,sLo,kLo,capLo⟩ := midTest k s L b tail.length _ ok
    have ord := st.imp (fun h => Nat.le_of_lt h)
    have hpow : k*u < 10^21 := vv ▸ cap
    have div := Nat.div_mul_le_self (s-k+1-2*L) L
    have sm : (s-k+1-2*L)/L*L+2*L ≤ k.properDivisors.sum id+1 := by omega
    have middle := tailCoverUniform hk lp (min_le_left _ _) (min_le_right _ _) vt cp
      (fun a ha => ⟨floors a ha,(pps a ha).2⟩) ord hpow capLo (sumk ▸ sLo) sm (sumk ▸ kLo) (cov lp)
    change Cover (k*u).properDivisors L ((k*u).properDivisors.sum id-L) at middle
    rw [vv] at middle
    have low : L ≤ n := vv ▸ (show L ≤ k by omega).trans (Nat.le_mul_of_pos_right _ hu)
    have rhs : 2*n+L ≤ sigma 1 n := by
      rw [hmul,←vv]
      simpa only [Nat.mul_assoc] using (Nat.le_of_not_gt near)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at rhs
    have hhi : n ≤ n.properDivisors.sum id-L := by
      change 2*n+L ≤ n.properDivisors.sum id+n at rhs
      omega
    obtain ⟨T,hT,hv⟩ := middle n low hhi
    exact ⟨f.abundant.pos,T,hT,hv⟩

theorem nearFastStop12_sound : StopSound12 (nearStop12 (fastStop12 prefixBits)) := by
  apply nearStop12_sound
  · intro n L lo b pre tail f cap nt floor hl cov ok
    rw [fastStop12_eq] at ok
    exact stopActual f cap nt floor hl cov ok
  · intro k s L b r lo ok
    unfold fastStop12 at ok
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

end OMA.WeirdTwelve

/- Trial division on a candidate product for the remaining prime powers. -/
namespace OMA.WeirdTwelve
open OMA.WeirdSeven OMA.WeirdSeven.H3

theorem primeDivisor_inFactors {fs : List (ℕ × ℕ)} {p : ℕ}
    (hv : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (hp : p.Prime) (hd : p ∣ factValue fs) :
    p ∈ fs.map Prod.fst := by
  have pos := factValuePos (fun a ha => ⟨(hv a ha).1.two_le,(hv a ha).2⟩)
  have m := hp.mem_primeFactors hd pos.ne'
  rwa [factorSupport hv,List.mem_toFinset] at m

theorem primeDivisor_floor {fs : List (ℕ × ℕ)} {b p : ℕ}
    (hv : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (floor : ∀ a∈fs, b≤a.1)
    (hp : p.Prime) (hd : p ∣ factValue fs) : b≤p := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (primeDivisor_inFactors hv hp hd)
  exact floor a ha

def roughPrimes12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

private theorem roughPrimes_spec :
    roughPrimes12 = (List.range' 2 508).filter (fun p : ℕ => decide p.Prime) := by
  decide +kernel

private theorem trialAtlas : Atlas 2 510 roughPrimes12 := by
  rw [roughPrimes_spec]
  refine ⟨by decide, ?_, (List.pairwise_lt_range' 1 (by decide)).filter _, ?_⟩
  · intro p hp lo hi
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,hi⟩,by simpa using hp⟩
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

/-- Removing at most 72 powers suffices for a positive product below 10²¹. -/
def stripTrial12 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel+1, x => if x % p = 0 then stripTrial12 p fuel (x / p) else x

private theorem stripTrial12_exact {p x : ℕ} (hp : p.Prime) (hn : ¬p ∣ x) {e fuel : ℕ}
    (he : e ≤ fuel) : stripTrial12 p fuel (p^e*x) = x := by
  induction fuel generalizing e with
  | zero => simp [show e=0 by omega,stripTrial12]
  | succ fuel ih =>
    cases e with
    | zero => simp [stripTrial12, Nat.dvd_iff_mod_eq_zero.not.mp hn]
    | succ e =>
      rw [pow_succ',Nat.mul_assoc,stripTrial12,Nat.mul_mod_right,if_pos rfl,
        Nat.mul_div_cancel_left _ hp.pos]
      exact ih (by omega)

def trialLoop12 (b : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], r, P => decide ((max b 510)^r ≤ P ∧ (r=0 → P=1))
  | p::ps, r, P => if P % p = 0 then
      decide (b≤p ∧ 0<r) && trialLoop12 b ps (r-1) (stripTrial12 p 72 P)
    else trialLoop12 b ps r P

def roughTrial12 (b r P : ℕ) : Bool := trialLoop12 b roughPrimes12 r P

private theorem minPowValue {x : ℕ} {fs : List (ℕ×ℕ)}
    (h : ∀ a∈fs, x≤a.1) (hp : ∀ a∈fs, a.1.Prime ∧ 0<a.2) :
    x^fs.length ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue]
  | cons a fs ih =>
    obtain ⟨p,e⟩ := a
    have pe := hp (p,e) (.head _)
    have h1 : p^1 ≤ p^e := Nat.pow_le_pow_right pe.1.pos pe.2
    rw [pow_one] at h1
    simp only [List.length_cons,pow_succ',factValue]
    apply Nat.mul_le_mul ((h _ (.head _)).trans h1)
    exact ih (fun a ha => h a (.tail _ ha)) (fun a ha => hp a (.tail _ ha))

private theorem trialLoop12_sound {lo b : ℕ} {ps : List ℕ} {fs : List (ℕ × ℕ)}
    (A : Atlas lo 510 ps) (primes : ∀ p∈ps, p.Prime)
    (sort : fs.Pairwise (fun a c => a.1<c.1)) (lower : ∀ a∈fs, lo≤a.1)
    (pr : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (floor : ∀ a∈fs, b≤a.1)
    (cap : factValue fs < 10^21) : trialLoop12 b ps fs.length (factValue fs) = true := by
  induction ps generalizing lo fs with
  | nil =>
    have l (a) (ha : a∈fs) : 510≤a.1 := A.head_le (pr a ha).1 (lower a ha)
    exact decide_eq_true ⟨minPowValue (fun a ha => max_le (floor a ha) (l a ha)) pr,
      fun hz => by rw [List.length_eq_zero_iff.mp hz]; rfl⟩
  | cons p ps ih =>
    have pp := primes p (.head _)
    have prip (q) (hq : q∈ps) := primes q (.tail _ hq)
    by_cases div : p∣factValue fs
    · have mem := primeDivisor_inFactors pr pp div
      cases fs with
      | nil => simp at mem
      | cons a fs =>
        obtain ⟨q,e⟩ := a
        have qlo : p≤q := A.head_le (pr (q,e) (.head _)).1 (lower _ (.head _))
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
        have phead : p=q := by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact eq.symm
          · have z := (List.pairwise_cons.mp sort).1 t ht
            omega
        subst q
        have sub (t) (ht : t∈fs) := pr t (.tail _ ht)
        have newlow (t) (ht : t∈fs) : p+1≤t.1 := (List.pairwise_cons.mp sort).1 t ht
        have pe := pr (p,e) (.head _)
        have co : ¬p∣factValue fs := by
          intro hd
          have := primeDivisor_floor sub newlow pp hd
          omega
        have valpos := factValuePos (fun a ha => ⟨(sub a ha).1.two_le,(sub a ha).2⟩)
        change p^e*factValue fs < 10^21 at cap
        have emax : e≤72 := by
          by_contra! e'
          have le : 2^73 ≤ p^e := (Nat.pow_le_pow_left pp.two_le _).trans (Nat.pow_le_pow_right pp.pos e')
          have mul := Nat.le_mul_of_pos_right (p^e) valpos
          omega
        rw [trialLoop12, if_pos (Nat.dvd_iff_mod_eq_zero.mp div)]
        simp only [List.length_cons,
          factValue,Nat.succ_sub_one,stripTrial12_exact pp co emax,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨⟨floor (p,e) (.head _),Nat.zero_lt_succ _⟩,?_⟩
        exact ih A.tail prip (List.pairwise_cons.mp sort).2 newlow sub (fun a ha => floor a (.tail _ ha))
          ((Nat.le_mul_of_pos_left _ (pow_pos pp.pos e)).trans_lt cap)
    · rw [trialLoop12,if_neg (Nat.dvd_iff_mod_eq_zero.not.mp div)]
      apply ih A.tail prip sort _ pr floor cap
      intro a ha
      have ple : p≤a.1 := A.head_le (pr a ha).1 (lower a ha)
      by_contra! low
      have eq : p = a.1 := by omega
      have hit : a.1 ∈ (factValue fs).primeFactors := by
        rw [factorSupport pr]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
      exact div (eq ▸ Nat.dvd_of_mem_primeFactors hit)

theorem roughTrial12_actual {b : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1))
    (pr : ∀ a∈fs, a.1.Prime ∧ 0<a.2) (floor : ∀ a∈fs, b≤a.1)
    (cap : factValue fs < 10^21) : roughTrial12 b fs.length (factValue fs) = true := by
  apply trialLoop12_sound trialAtlas _ sort (fun a ha => (pr a ha).1.two_le) pr floor cap
  intro p hp
  rw [roughPrimes_spec] at hp
  simpa using (List.mem_filter.mp hp).2

theorem Actual.tailPrimeRestrictions {n b : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (floor : ∀ a∈tail, b≤a.1) :
    Odd (factValue tail) ∧ ∀ p, p.Prime → p ∣ factValue tail → b≤p := by
  have facts := fun a (ha : a∈tail) => f.factors a (List.mem_append_right _ ha)
  refine ⟨?_,fun _ hp hd => primeDivisor_floor (fun a h => ⟨(facts a h).1,(facts a h).2.2⟩) floor hp hd⟩
  have oddProd (t : List (ℕ×ℕ)) (odd : ∀ a∈t, Odd a.1) : Odd (factValue t) := by
    induction t with
    | nil => exact ⟨0,rfl⟩
    | cons a t ih =>
      obtain ⟨q,i⟩ := a
      exact (odd (q,i) (.head _)).pow.mul (ih (fun c hc => odd c (.tail _ hc)))
  exact oddProd tail (fun a h => (facts a h).2.1)

theorem Actual.roughTrial12_ok {n b : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (hc : n < 10^21) (floor : ∀ a∈tail, b≤a.1) :
    roughTrial12 b tail.length (factValue tail) = true := by
  have val := f.value
  rw [factValue_append_factors] at val
  have pos := factValue_pos_of_valid (factValid_append_split f.valid).1
  apply roughTrial12_actual (List.pairwise_append.mp f.sorted).2.1 _ floor
    ((Nat.le_mul_of_pos_left _ pos).trans_lt (val.trans_lt hc))
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1,h.2.2⟩

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

/-- Only multiples of the newly added prime can occur for the first time. -/
def newLowDivs (k k' p L : ℕ) : List ℕ :=
  (((List.range ((L-1)/p)).map fun j => p*(j+1)).filter fun d => k'%d==0 && k%d != 0)

def extendPrefixBits (k k' p L bits : ℕ) : ℕ :=
  if L ≤ p then bits else addLowBits L bits (newLowDivs k k' p L)

theorem extendPrefixBits_witnesses {k k' p L bits : ℕ} (hp : 0<p) (hk' : 0<k')
    (hd : k ∣ k') (h : BitWitnesses k.divisors L bits) :
    BitWitnesses k'.divisors L (extendPrefixBits k k' p L bits) := by
  have sub : k.divisors ⊆ k'.divisors := fun _ hx =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans hd,hk'.ne'⟩
  unfold extendPrefixBits
  split
  · intro z hz hb
    obtain ⟨T,hT,hz'⟩ := h z hz hb
    exact ⟨T,hT.trans sub,hz'⟩
  · have hn : (newLowDivs k k' p L).Nodup :=
      (List.nodup_range.map (f:=fun j : ℕ => p*(j+1)) (fun _ _ he => by
        have eq := Nat.eq_of_mul_eq_mul_left hp he
        omega)).filter _
    have hv {x : ℕ} (hx : x ∈ newLowDivs k k' p L) : k'%x=0 ∧ k%x≠0 := by
      have hb := (List.mem_filter.mp hx).2
      simpa only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] using hb
    have fresh := addLowBits_sound h hn (fun x hx hdv =>
      (hv hx).2 (Nat.mod_eq_zero_of_dvd (Nat.mem_divisors.mp hdv).1))
    intro z hz hb
    obtain ⟨T,hT,hz'⟩ := fresh z hz hb
    refine ⟨T,hT.trans (Finset.union_subset sub ?_),hz'⟩
    intro x hx
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hv (List.mem_toFinset.mp hx)).1,hk'.ne'⟩

def oddExponentCount : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (_,e)::fs => if e%2=1 then oddExponentCount fs + 1 else oddExponentCount fs

theorem oddExponentCount_dvd (fs : List (ℕ×ℕ))
    (ho : ∀ pe ∈ fs, Odd pe.1) : 2 ^ oddExponentCount fs ∣ factSigma fs := by
  induction fs with
  | nil => simp [oddExponentCount,factSigma]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    have ht := ih (fun pe hm => ho pe (List.mem_cons_of_mem _ hm))
    simp only [oddExponentCount,factSigma]
    split
    · rename_i he
      have hp := ho (p,e) (by simp)
      obtain ⟨j,hj⟩ := hp
      have two : 2 ∣ p+1 := ⟨j+1,by dsimp at hj; omega⟩
      have hg := two.trans (succDvdGeomOdd (Nat.odd_iff.mpr he))
      rw [pow_succ,Nat.mul_comm _ 2]
      exact Nat.mul_dvd_mul hg ht
    · exact dvd_mul_of_dvd_right ht _

theorem sigmaTailDvdTwoPow {fs : List (ℕ×ℕ)} {h : ℕ}
    (valid : factValid fs = true) (odd : ∀ pe ∈ fs, Odd pe.1)
    (bound : h ≤ oddExponentCount fs) : 2^h ∣ sigma 1 (factValue fs) := by
  rw [sigmaFact fs valid]
  exact (pow_dvd_pow _ bound).trans (oddExponentCount_dvd fs odd)

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

private def evenBases : List (ℕ×ℕ) → List ℕ
  | [] => []
  | (p,e)::fs => if e%2=1 then evenBases fs else p::evenBases fs

private theorem evenBaseProperties (fs : List (ℕ×ℕ)) :
    (evenBases fs).Sublist (fs.map Prod.fst) ∧ (evenBases fs).length + oddExponentCount fs = fs.length := by
  induction fs with
  | nil => simp [evenBases,oddExponentCount]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    rcases ih with ⟨hne,hlen⟩
    by_cases he : e%2=1
    · simpa [evenBases,oddExponentCount,he, Nat.add_assoc] using
        And.intro (hne.cons p) (show (evenBases fs).length+(oddExponentCount fs+1)=fs.length+1 by omega)
    · simpa [evenBases,oddExponentCount,he] using
        And.intro (hne.cons_cons p) (show (evenBases fs).length+1+oddExponentCount fs=fs.length+1 by omega)

private theorem evenBaseCost (fs : List (ℕ×ℕ)) (pos : ∀ x ∈ fs, 0<x.1 ∧ 0<x.2) :
    (fs.map Prod.fst).prod * (evenBases fs).prod ≤ factValue fs := by
  induction fs with
  | nil => simp [factValue,evenBases]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    have ⟨hp,he⟩ := pos (p,e) (by simp)
    have ht := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    by_cases odd : e%2=1
    · simp only [List.map_cons, List.prod_cons, evenBases, if_pos odd, factValue]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (by simpa using (Nat.pow_le_pow_right hp (show 1 ≤ e by exact he))) ht
    · have h2 : 2 ≤ e := by change 0<e at he; omega
      simp only [List.map_cons,List.prod_cons,evenBases,if_neg odd,factValue]
      have eq : p*(fs.map Prod.fst).prod*(p*(evenBases fs).prod)=
          p^2*((fs.map Prod.fst).prod*(evenBases fs).prod) := by ring
      rw [eq]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hp h2) ht

private theorem takeShift (xs : List ℕ) (a j : ℕ) (ord : (a::xs).Pairwise (·≤·))
    (hlen : j ≤ xs.length) : ((a::xs).take j).prod ≤ (xs.take j).prod := by
  induction xs generalizing a j with
  | nil =>
    have hj : j=0 := by simpa using hlen
    simp [hj]
  | cons b xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hb := (List.pairwise_cons.mp ord).1 b (by simp)
      exact Nat.mul_le_mul hb (ih b j (List.pairwise_cons.mp ord).2 (by simpa using hlen))

private theorem takeCostSub {xs ys : List ℕ} (sub : ys.Sublist xs) (ord : xs.Pairwise (·≤·)) :
    (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | cons _ sub ih =>
    exact (takeShift _ _ _ ord sub.length_le).trans (ih (List.pairwise_cons.mp ord).2)
  | cons_cons a _ ih =>
    exact Nat.mul_le_mul_left _ (ih (List.pairwise_cons.mp ord).2)

private theorem prodCostCompare {xs ys : List ℕ} (le : List.Forall₂ (·≤·) xs ys) :
    xs.prod ≤ ys.prod ∧ ∀ i, (xs.take i).prod ≤ (ys.take i).prod := by
  induction le with
  | nil => simp
  | cons hab _ ih =>
    refine ⟨Nat.mul_le_mul hab ih.1,?_⟩
    intro i
    cases i with
    | zero => simp
    | succ i => exact Nat.mul_le_mul hab (ih.2 i)

/-- If all mandatory tail factors and the first j extra factors already exceed
the size budget, fewer than j tail exponents are even. -/
theorem oddCountOfCost {fs : List (ℕ×ℕ)} {mins : List ℕ} {h hi : ℕ}
    (pos : ∀ x ∈ fs, 0<x.1 ∧ 0<x.2) (ord : (fs.map Prod.fst).Pairwise (·≤·))
    (bounds : List.Forall₂ (·≤·) mins (fs.map Prod.fst))
    (hlen : h ≤ fs.length) (size : factValue fs ≤ hi)
    (fail : hi < mins.prod*(mins.take (fs.length-h+1)).prod) : h ≤ oddExponentCount fs := by
  by_contra! hn
  obtain ⟨hsub,hlen'⟩ := evenBaseProperties fs
  let j := fs.length-h+1
  have hj : j ≤ (evenBases fs).length := by dsimp [j]; omega
  have hcost := takeCostSub ((List.take_sublist j (evenBases fs)).trans hsub) ord
  rw [List.length_take,Nat.min_eq_left hj] at hcost
  have ht : ((evenBases fs).take j).prod ≤ (evenBases fs).prod := by
    apply Nat.le_of_dvd (List.prod_pos ?_)
    · exact ⟨_,(List.prod_take_mul_prod_drop (evenBases fs) j).symm⟩
    · intro x hx
      obtain ⟨pe,hpe,rfl⟩ := List.mem_map.mp (hsub.subset hx)
      exact (pos pe hpe).1
  have cmp := prodCostCompare bounds
  have all := (Nat.mul_le_mul cmp.1 ((cmp.2 j).trans (hcost.trans ht))).trans (evenBaseCost fs pos)
  exact Nat.not_lt_of_ge (all.trans size) fail

end OMA.WeirdTwelve

/- A lower bound for the power of two in the divisor sum of the remaining factors. -/
namespace OMA.WeirdTwelve
open ArithmeticFunction OMA.WeirdSeven

def oddFloorProd12 (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => b*oddFloorProd12 (b+2) r

def parityGain12 (b remaining nominal hi : ℕ) : ℕ :=
  match remaining with
  | 0 => 0
  | r+1 => if hi < nominal*b then r+1 else parityGain12 (b+2) r (nominal*b) hi

private theorem parityGain_spec (b r nominal hi : ℕ) :
    let h := parityGain12 b r nominal hi
    h ≤ r ∧ (0 < h → hi < nominal * oddFloorProd12 b (r-h+1)) := by
  induction r generalizing b nominal with
  | zero => simp [parityGain12]
  | succ r ih =>
    dsimp only
    rw [parityGain12]
    split
    next cut => simpa [oddFloorProd12] using cut
    next nocut =>
      obtain ⟨bound,rest⟩ := ih (b+2) (nominal*b)
      refine ⟨by omega,?_⟩
      intro hp
      have h := rest hp
      rw [show r+1-parityGain12 (b+2) r (nominal*b) hi+1 =
          (r-parityGain12 (b+2) r (nominal*b) hi+1)+1 by omega,oddFloorProd12,←Nat.mul_assoc]
      exact h

private theorem oddFloor_le_take {b : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a∈fs, Odd a.1)
    (floor : ∀ a∈fs, b ≤ a.1) {j : ℕ} (len : j ≤ fs.length) :
    oddFloorProd12 b j ≤ ((fs.map Prod.fst).take j).prod := by
  induction fs generalizing b j with
  | nil => simp_all [oddFloorProd12]
  | cons a fs ih =>
    cases j with
    | zero => simp [oddFloorProd12]
    | succ j =>
      obtain ⟨ord,sort'⟩ := List.pairwise_cons.mp sort
      have low := floor a (.head _)
      have lo (c) (hc : c ∈ fs) : b+2 ≤ c.1 := by
        obtain ⟨k,hk⟩ := odd a (.head _)
        obtain ⟨t,ht⟩ := odd c (.tail _ hc)
        have h := ord c hc
        omega
      simp only [oddFloorProd12,List.map_cons,List.take_succ_cons,List.prod_cons]
      exact Nat.mul_le_mul low (ih sort' (fun c hc => odd c (.tail _ hc)) lo (by simpa using len))

theorem oddFloorProd12_le_rad {b : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a∈fs, Odd a.1)
    (floor : ∀ a∈fs, b ≤ a.1) :
    oddFloorProd12 b fs.length ≤ (fs.map Prod.fst).prod := by
  have h := oddFloor_le_take sort odd floor (le_refl fs.length)
  rw [List.take_of_length_le (by simp)] at h
  exact h

theorem parityGain12_le_count {b nominal hi : ℕ} {fs : List (ℕ×ℕ)}
    (sort : fs.Pairwise (fun a c => a.1 < c.1)) (odd : ∀ a∈fs, Odd a.1)
    (pos : ∀ a∈fs, 0 < a.1 ∧ 0 < a.2) (floor : ∀ a∈fs, b ≤ a.1)
    (rad : nominal ≤ (fs.map Prod.fst).prod) (size : factValue fs ≤ hi) :
    parityGain12 b fs.length nominal hi ≤ oddExponentCount fs := by
  let h := parityGain12 b fs.length nominal hi
  obtain ⟨bound,fail⟩ := parityGain_spec b fs.length nominal hi
  by_cases zero : h=0
  · change h ≤ _
    omega
  have hp : 0 < h := by omega
  have len : fs.length-h+1 ≤ fs.length := by omega
  have lt := fail hp
  have prod := oddFloor_le_take sort odd floor len
  apply oddCountOfCost (mins:=fs.map Prod.fst) pos _ _ bound size (lt.trans_le (Nat.mul_le_mul rad prod))
  · apply List.pairwise_map.mpr
    exact sort.imp fun h => Nat.le_of_lt h
  · exact List.forall₂_same.mpr (fun _ _ => le_rfl)

def adjustMod12 (k s b r : ℕ) : ℕ :=
  s*2^(parityGain12 b r (oddFloorProd12 b r) ((10^21-1)/k))

theorem Actual.parityModulus_dvd {n b nominal hi : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (floor : ∀ a∈tail, b ≤ a.1)
    (rad : nominal ≤ (tail.map Prod.fst).prod) (size : factValue tail ≤ hi) :
    factSigma pre * 2^(parityGain12 b tail.length nominal hi) ∣ sigma 1 n := by
  obtain ⟨vp,vt,cp⟩ := factValid_append_split f.valid
  have pr := fun a (ha : a∈tail) => f.factors a (List.mem_append_right _ ha)
  have odd := fun a ha => (pr a ha).2.1
  have bound := parityGain12_le_count (List.pairwise_append.mp f.sorted).2.1 odd
    (fun a ha => ⟨(pr a ha).1.pos,(pr a ha).2.2⟩) floor rad size
  have tailDvd := sigmaTailDvdTwoPow vt odd bound
  have val := f.value
  rw [factValue_append_factors] at val
  rw [←val,isMultiplicative_sigma.map_mul_of_coprime cp,sigmaFact pre vp]
  exact Nat.mul_dvd_mul_left _ tailDvd

theorem Actual.adjustMod12_dvd {n b : ℕ} {pre tail : List (ℕ×ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) (floor : ∀ a∈tail, b ≤ a.1) :
    adjustMod12 (factValue pre) (factSigma pre) b tail.length ∣ sigma 1 n := by
  have val := f.value
  rw [factValue_append_factors] at val
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  apply f.parityModulus_dvd floor (oddFloorProd12_le_rad (List.pairwise_append.mp f.sorted).2.1
    (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.1) floor)
  apply (Nat.le_div_iff_mul_le vp).mpr
  rw [Nat.mul_comm,val]
  omega

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdTwelve

def parityStop12 (bits : ℕ → ℕ → ℕ) (k s L b r lo : ℕ) : Bool :=
  probeStop12 (roughTrial12 b r) (bits k L) k s L b r lo ((10^21-1)/k) (adjustMod12 k s b r)

theorem parityStop12_middle (bits : ℕ → ℕ → ℕ) : MiddleTest12 (parityStop12 bits) := by
  intro k s L b r lo ok
  unfold parityStop12 probeStop12 at ok
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem parityStop12_sound {bits : ℕ → ℕ → ℕ}
    (valid : ∀ {k u L}, 0<k → L≤k*u → ∀ e<L, (bits k L).testBit e=true →
      ∃ T ⊆ (k*u).properDivisors, T.sum id=e) : StopSound12 (parityStop12 bits) := by
  intro n L lo b pre tail a cap nt floors hlow cov ok
  obtain ⟨vp,vt,cp⟩ := factValid_append_split a.valid
  have hk := factValue_pos_of_valid vp
  have ht := factValue_pos_of_valid vt
  have sg := sigmaFact pre vp
  have val := a.value
  rw [factValue_append_factors] at val
  have pp := fun x (hx : x∈tail) => And.intro (floors x hx)
    (a.factors x (List.mem_append_right pre hx)).2.2
  have ord := (List.pairwise_append.mp a.sorted).2.1.imp (fun h => Nat.le_of_lt h)
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have j := a.abundant
    unfold Nat.Abundant at j
    omega
  have mid := parityStop12_middle bits _ _ _ _ _ _ ok
  have lp := mid.1
  have sLo := mid.2.1
  have defic := a.deficientPrefix nt
  have lower : L ≤ factValue pre := by omega
  have lower' := lower.trans (Nat.le_mul_of_pos_right _ ht)
  have yes := a.roughTrial12_ok cap floors
  rw [←val] at cap ab ⊢
  have hi : factValue tail ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  have sp0 : 0<factSigma pre := by
    rw [←sg,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have sp : 0<adjustMod12 (factValue pre) (factSigma pre) b tail.length := by
    unfold adjustMod12; positivity
  have dv := a.adjustMod12_dvd (val ▸ cap) floors
  rw [←val] at dv
  exact probeStop12_sound hk sg vt cp pp ord cap (fun _ => hlow) hi sp dv yes ab lower'
    (cov lp) (valid hk lower') ok

def fullParity12 (bits : ℕ → ℕ → ℕ) : StopTest12 :=
  stopAM12 (nearStop12 (parityStop12 bits))

theorem fullParity12_sound {bits : ℕ → ℕ → ℕ}
    (valid : ∀ {k u L}, 0<k → L≤k*u → ∀ e<L, (bits k L).testBit e=true →
      ∃ T ⊆ (k*u).properDivisors, T.sum id=e) : StopSound12 (fullParity12 bits) := by
  intro n L lo b pre tail a cap nt floors hlow cov ok
  exact nearStop12_sound (parityStop12_sound valid) (parityStop12_middle bits)
    a cap nt floors hlow cov (stopAM12_actual a cap ok)

theorem fullParity12_prefix : StopSound12 (fullParity12 prefixBits) :=
  fullParity12_sound (fun hk hl => prefixBits_sound hk hl)

end OMA.WeirdTwelve

open ArithmeticFunction OMA.WeirdSeven

namespace OMA.WeirdTwelve

/-- A repaired prefix, its coverage threshold, and the size of the subset-sum calculation. -/
structure RepairSeed where
  factors : List (ℕ × ℕ)
  lower : ℕ
  count : ℕ
deriving DecidableEq

private def repairBits : List ℕ → ℕ
  | [] => 1
  | d::ds => let b := repairBits ds; b ||| (b <<< d)

private theorem repairBitSum {ds : List ℕ} {z : ℕ}
    (hd : ds.Nodup) (hb : (repairBits ds).testBit z = true) :
    ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have h := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hd
    simp only [repairBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with hold | ⟨hle,hnew⟩
    · obtain ⟨T,hs,hv⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hv⟩
    · obtain ⟨T,hs,hv⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hv]
      omega

private def repairDivs (fs : List (ℕ×ℕ)) :=
  ((firstFourDivList fs).filter (· < factValue fs)).insertionSort (· ≤ ·)

def RepairSeed.ok (c : RepairSeed) : Bool :=
  let n := factValue c.factors
  let all := repairDivs c.factors
  let ds := all.take c.count
  let rem := all.drop c.count
  let H := ds.sum-c.lower
  let W := H-c.lower+1
  factValid c.factors && decide (c.lower ≤ H) && decide ds.Nodup &&
    decide ((repairBits ds >>> c.lower) % 2^W = 2^W-1) &&
    decide rem.Nodup && rem.all (fun d => decide (d ∉ ds)) &&
    coverGaps W rem && all.all (fun d => decide (n % d = 0 ∧ d < n)) &&
    decide (factSigma c.factors = n + c.lower + H + rem.sum)

theorem RepairSeed.sound (c : RepairSeed) (ok : c.ok = true) :
    GrowCover (factValue c.factors) c.lower := by
  let n := factValue c.factors
  let all := repairDivs c.factors
  let ds := all.take c.count
  let rem := all.drop c.count
  let H := ds.sum-c.lower
  let W := H-c.lower+1
  change (factValid c.factors && decide (c.lower ≤ H) && decide ds.Nodup &&
    decide ((repairBits ds >>> c.lower) % 2^W = 2^W-1) &&
    decide rem.Nodup && rem.all (fun d => decide (d ∉ ds)) &&
    coverGaps W rem && all.all (fun d => decide (n % d = 0 ∧ d < n)) &&
    decide (factSigma c.factors = n + c.lower + H + rem.sum)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv,hLH⟩,hd⟩,hbits⟩,hnd⟩,hf⟩,hg⟩,hdiv⟩,hsum⟩ := ok
  have hbase : Cover ds.toFinset c.lower H := by
    intro z hl hh
    apply repairBitSum hd
    have h := congrArg (fun a : ℕ => a.testBit (z-c.lower)) hbits
    have hidx : z-c.lower < W := by dsimp [W]; omega
    simpa [hidx, show c.lower + (z-c.lower) = z by omega] using h
  have hcover := hbase.extendList hLH rem hnd (fun d h hmem =>
    (of_decide_eq_true (List.all_eq_true.mp hf d h)) (List.mem_toFinset.mp hmem)) hg
  have hsub : ds.toFinset ∪ rem.toFinset ⊆ n.properDivisors := by
    intro d hd
    have hm : d ∈ ds ++ rem := by simpa using hd
    change d ∈ all.take c.count ++ all.drop c.count at hm
    rw [List.take_append_drop] at hm
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hm)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1,h2⟩
  have he := sigmaFact c.factors hv
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  change n.properDivisors.sum id + n = factSigma c.factors at he
  change Cover n.properDivisors c.lower (n.properDivisors.sum id-c.lower)
  rw [show n.properDivisors.sum id-c.lower = H+rem.sum by omega]
  exact hcover.mono hsub

end OMA.WeirdTwelve

open OMA.WeirdSeven

namespace OMA.WeirdTwelve

private def repairBatch0 : List RepairSeed := [
  ⟨[(3,1),(5,1),(7,1),(17,1),(113,1)],15,7⟩,
  ⟨[(3,1),(5,1),(7,1),(17,1),(127,1)],15,7⟩,
  ⟨[(3,1),(5,1),(7,1),(17,1),(131,1)],15,7⟩,
  ⟨[(3,1),(5,1),(7,1),(17,1),(137,1)],15,7⟩,
  ⟨[(3,1),(5,1),(7,1),(17,1),(139,1)],15,7⟩,
  ⟨[(3,1),(5,1),(7,1),(17,1),(149,1)],15,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(101,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(103,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(107,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(109,1)],18,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch0_ok : repairBatch0.all RepairSeed.ok = true := by decide +kernel

private def repairBatch1 : List RepairSeed := [
  ⟨[(3,1),(5,1),(7,1),(19,1),(113,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(127,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(131,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(137,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(19,1),(139,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(23,1),(127,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(23,1),(131,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(23,1),(137,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(23,1),(139,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(41,1)],18,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch1_ok : repairBatch1.all RepairSeed.ok = true := by decide +kernel

private def repairBatch2 : List RepairSeed := [
  ⟨[(3,1),(5,1),(7,1),(37,1),(41,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(41,3)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(43,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(43,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(43,3)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(47,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(47,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(53,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(53,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(59,1)],18,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch2_ok : repairBatch2.all RepairSeed.ok = true := by decide +kernel

private def repairBatch3 : List RepairSeed := [
  ⟨[(3,1),(5,1),(7,1),(37,1),(59,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(61,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(61,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(67,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(67,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(71,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(71,2)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(73,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(79,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(83,1)],18,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch3_ok : repairBatch3.all RepairSeed.ok = true := by decide +kernel

private def repairBatch4 : List RepairSeed := [
  ⟨[(3,1),(5,1),(7,1),(37,1),(89,1)],18,7⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(97,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(101,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(103,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(37,1),(107,1)],18,10⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1),(67,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1),(67,2)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1),(71,1)],71,10⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1),(73,1)],71,10⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1),(79,1)],71,10⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch4_ok : repairBatch4.all RepairSeed.ok = true := by decide +kernel

private def repairBatch5 : List RepairSeed := [
  ⟨[(3,1),(5,1),(7,1),(53,1),(83,1)],71,10⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1),(89,1)],71,10⟩,
  ⟨[(3,1),(5,1),(7,1),(53,1),(97,1)],71,10⟩,
  ⟨[(3,1),(5,1),(7,1),(59,1),(71,1)],74,11⟩,
  ⟨[(3,1),(5,1),(7,1),(59,1),(73,1)],18,9⟩,
  ⟨[(3,1),(5,1),(7,1),(59,1),(79,1)],74,10⟩,
  ⟨[(3,1),(5,1),(7,1),(59,1),(83,1)],74,10⟩,
  ⟨[(3,1),(5,1),(7,1),(59,1),(89,1)],74,10⟩,
  ⟨[(3,1),(5,1),(7,1),(59,1),(97,1)],74,10⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1),(53,1)],29,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch5_ok : repairBatch5.all RepairSeed.ok = true := by decide +kernel

private def repairBatch6 : List RepairSeed := [
  ⟨[(3,1),(5,1),(11,1),(31,1),(53,2)],29,8⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1),(59,1)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1),(59,2)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1),(61,1)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(31,1),(61,2)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(37,1),(59,1)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(37,1),(59,2)],29,9⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(43,1)],41,8⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(43,2)],41,8⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(47,1)],44,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch6_ok : repairBatch6.all RepairSeed.ok = true := by decide +kernel

private def repairBatch7 : List RepairSeed := [
  ⟨[(3,1),(5,1),(11,1),(41,1),(47,2)],44,9⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(53,1)],44,9⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(53,2)],44,9⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(59,1)],44,8⟩,
  ⟨[(3,1),(5,1),(11,1),(41,1),(59,2)],44,8⟩,
  ⟨[(3,1),(5,1),(11,1),(43,1),(47,1)],41,8⟩,
  ⟨[(3,1),(5,1),(11,1),(43,1),(47,2)],41,8⟩,
  ⟨[(3,1),(5,1),(11,1),(43,1),(53,1)],41,8⟩,
  ⟨[(3,1),(5,1),(11,1),(43,1),(53,2)],41,8⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(59,1)],70,9⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch7_ok : repairBatch7.all RepairSeed.ok = true := by decide +kernel

private def repairBatch8 : List RepairSeed := [
  ⟨[(3,1),(5,1),(13,1),(19,1),(59,2)],70,9⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(61,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(61,2)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(67,1)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(19,1),(67,2)],50,9⟩,
  ⟨[(3,1),(5,1),(13,1),(23,1),(59,1)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(23,1),(59,2)],51,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(37,1)],31,7⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(37,2)],31,7⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(37,3)],31,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch8_ok : repairBatch8.all RepairSeed.ok = true := by decide +kernel

private def repairBatch9 : List RepairSeed := [
  ⟨[(3,1),(5,1),(13,1),(31,1),(41,1)],39,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(41,2)],39,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(41,3)],39,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(43,1)],42,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(43,2)],42,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(47,1)],78,10⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(47,2)],78,10⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(53,1)],42,9⟩,
  ⟨[(3,1),(5,1),(13,1),(31,1),(53,2)],42,9⟩,
  ⟨[(3,1),(7,1),(11,1),(17,1),(43,1)],31,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch9_ok : repairBatch9.all RepairSeed.ok = true := by decide +kernel

private def repairBatch10 : List RepairSeed := [
  ⟨[(3,1),(7,1),(11,1),(17,1),(43,2)],31,8⟩,
  ⟨[(3,1),(7,1),(11,1),(17,1),(43,3)],31,8⟩,
  ⟨[(3,1),(7,1),(11,1),(17,1),(47,1)],31,10⟩,
  ⟨[(3,1),(7,1),(11,1),(17,1),(47,2)],31,10⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(29,1)],83,10⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(29,2)],83,10⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(29,3)],83,10⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(31,1)],21,7⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(31,2)],21,7⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(31,3)],21,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch10_ok : repairBatch10.all RepairSeed.ok = true := by decide +kernel

private def repairBatch11 : List RepairSeed := [
  ⟨[(3,1),(7,1),(11,1),(23,1),(37,1)],87,11⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(37,2)],87,11⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(37,3)],87,11⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(41,1)],51,9⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(41,2)],51,9⟩,
  ⟨[(3,1),(7,1),(11,1),(23,1),(41,3)],51,9⟩,
  ⟨[(3,1),(7,1),(11,1),(31,1),(37,1)],31,7⟩,
  ⟨[(3,1),(7,1),(11,1),(31,1),(37,2)],31,7⟩,
  ⟨[(3,1),(7,1),(11,1),(31,1),(37,3)],31,7⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(29,1)],20,6⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch11_ok : repairBatch11.all RepairSeed.ok = true := by decide +kernel

private def repairBatch12 : List RepairSeed := [
  ⟨[(3,1),(7,1),(13,1),(23,1),(29,2)],20,6⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(29,3)],20,6⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(31,1)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(31,2)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(31,3)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(37,1)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(37,2)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(23,1),(37,3)],20,8⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(31,1)],28,7⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(31,2)],28,7⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch12_ok : repairBatch12.all RepairSeed.ok = true := by decide +kernel

private def repairBatch13 : List RepairSeed := [
  ⟨[(3,1),(7,1),(13,1),(29,1),(31,3)],28,7⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(37,1)],28,8⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(37,2)],28,8⟩,
  ⟨[(3,1),(7,1),(13,1),(29,1),(37,3)],28,8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem repairBatch13_ok : repairBatch13.all RepairSeed.ok = true := by decide +kernel

def repairSeeds : List RepairSeed :=
  repairBatch0 ++ repairBatch1 ++ repairBatch2 ++ repairBatch3 ++ repairBatch4 ++ repairBatch5 ++ repairBatch6 ++ repairBatch7 ++ repairBatch8 ++ repairBatch9 ++ repairBatch10 ++ repairBatch11 ++ repairBatch12 ++ repairBatch13

private theorem repairSeeds_ok : repairSeeds.all RepairSeed.ok = true := by
  simp only [repairSeeds, List.all_append, repairBatch0_ok, repairBatch1_ok, repairBatch2_ok, repairBatch3_ok, repairBatch4_ok, repairBatch5_ok, repairBatch6_ok, repairBatch7_ok, repairBatch8_ok, repairBatch9_ok, repairBatch10_ok, repairBatch11_ok, repairBatch12_ok, repairBatch13_ok]
  rfl

theorem repairSeeds_sound {c : RepairSeed} (hc : c ∈ repairSeeds) :
    GrowCover (factValue c.factors) c.lower :=
  c.sound (List.all_eq_true.mp repairSeeds_ok c hc)

def lookupRepair (fs : List (ℕ × ℕ)) : Option ℕ :=
  (repairSeeds.find? (fun c => c.factors == fs)).map RepairSeed.lower

theorem lookupRepair_sound {fs : List (ℕ × ℕ)} {L : ℕ} (h : lookupRepair fs = some L) :
    GrowCover (factValue fs) L := by
  unfold lookupRepair at h
  cases he : repairSeeds.find? (fun c => c.factors == fs) with
  | none => simp [he] at h
  | some c =>
    have hm := List.mem_of_find?_eq_some he
    have hb : (c.factors == fs) = true := List.find?_some (p := fun a : RepairSeed => a.factors == fs) he
    have hf : c.factors = fs := beq_iff_eq.mp hb
    simp only [he, Option.map_some, Option.some.injEq] at h
    simpa only [hf, h] using repairSeeds_sound hm

end OMA.WeirdTwelve

/- Kernel certificate for the twelve-prime factor search. -/

namespace OMA.WeirdTwelve.KernelRootPrimitive
open OMA.WeirdSeven OMA.WeirdSeven.H3
private abbrev S : StopTest12 := fullParity12 prefixBits
private abbrev A : SeedLookup := initialSeed?
private abbrev R : SeedLookup := lookupRepair

private abbrev accepts := nodeTest12 S A R 1300
private abbrev children (r : ℕ) (n : KernelNode12) := (childNodes12 A R 1300 r n).getD []

private def n3 : KernelNode12 := ⟨[(3,1)],3,4,0,primeAtlas.drop 0⟩
private abbrev c3 := children 9 n3
private def n15 : KernelNode12 := ⟨[(3,1),(5,1)],15,24,0,primeAtlas.drop 1⟩
private abbrev c15 := children 8 n15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_0 : childSlice12 (accepts 9) c15 0 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_9 : childSlice12 (accepts 9) c15 9 6 := by decide +kernel
private def n195 : KernelNode12 := ⟨[(3,1),(5,1),(13,1)],195,336,0,primeAtlas.drop 4⟩
private abbrev c195 := children 7 n195
private def n3315 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(17,1)],3315,6048,28,primeAtlas.drop 5⟩
private abbrev c3315 := children 6 n3315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_0 : childSlice12 (accepts 7) c3315 0 5 := by decide +kernel
private def n76245 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(17,1),(23,1)],76245,145152,28,primeAtlas.drop 7⟩
private abbrev c76245 := children 5 n76245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch76245_0 : childSlice12 (accepts 6) c76245 0 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch76245_14 : childSlice12 (accepts 6) c76245 14 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch76245_17 : childSlice12 (accepts 6) c76245 17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch76245_20 : childSlice12 (accepts 6) c76245 20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch76245_24 : childSlice12 (accepts 6) c76245 24 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch76245_30 : childSlice12 (accepts 6) c76245 30 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed76245 : accepts 7 n76245 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch76245_0
  apply suffixOfSlice12 batch76245_14
  apply suffixOfSlice12 batch76245_17
  apply suffixOfSlice12 batch76245_20
  apply suffixOfSlice12 batch76245_24
  apply suffixOfSlice12 batch76245_30
  exact suffixEnd12 (i := 45) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_5 : childSlice12 (accepts 7) c3315 5 1 := sliceOne12 (x := n76245) (by decide +kernel) closed76245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_6 : childSlice12 (accepts 7) c3315 6 7 := by decide +kernel
private def n102765 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(17,1),(31,1)],102765,193536,28,primeAtlas.drop 9⟩
private abbrev c102765 := children 5 n102765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch102765_0 : childSlice12 (accepts 6) c102765 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch102765_3 : childSlice12 (accepts 6) c102765 3 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch102765_6 : childSlice12 (accepts 6) c102765 6 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch102765_9 : childSlice12 (accepts 6) c102765 9 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch102765_22 : childSlice12 (accepts 6) c102765 22 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed102765 : accepts 7 n102765 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch102765_0
  apply suffixOfSlice12 batch102765_3
  apply suffixOfSlice12 batch102765_6
  apply suffixOfSlice12 batch102765_9
  apply suffixOfSlice12 batch102765_22
  exact suffixEnd12 (i := 32) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_13 : childSlice12 (accepts 7) c3315 13 1 := sliceOne12 (x := n102765) (by decide +kernel) closed102765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_14 : childSlice12 (accepts 7) c3315 14 2 := by decide +kernel
private def n122655 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(17,1),(37,1)],122655,229824,28,primeAtlas.drop 10⟩
private abbrev c122655 := children 5 n122655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch122655_0 : childSlice12 (accepts 6) c122655 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch122655_3 : childSlice12 (accepts 6) c122655 3 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch122655_9 : childSlice12 (accepts 6) c122655 9 18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed122655 : accepts 7 n122655 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch122655_0
  apply suffixOfSlice12 batch122655_3
  apply suffixOfSlice12 batch122655_9
  exact suffixEnd12 (i := 27) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_16 : childSlice12 (accepts 7) c3315 16 1 := sliceOne12 (x := n122655) (by decide +kernel) closed122655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_17 : childSlice12 (accepts 7) c3315 17 2 := by decide +kernel
private def n135915 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(17,1),(41,1)],135915,254016,28,primeAtlas.drop 11⟩
private abbrev c135915 := children 5 n135915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch135915_0 : childSlice12 (accepts 6) c135915 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch135915_6 : childSlice12 (accepts 6) c135915 6 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed135915 : accepts 7 n135915 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch135915_0
  apply suffixOfSlice12 batch135915_6
  exact suffixEnd12 (i := 23) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_19 : childSlice12 (accepts 7) c3315 19 1 := sliceOne12 (x := n135915) (by decide +kernel) closed135915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_20 : childSlice12 (accepts 7) c3315 20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_22 : childSlice12 (accepts 7) c3315 22 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_23 : childSlice12 (accepts 7) c3315 23 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3315_30 : childSlice12 (accepts 7) c3315 30 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3315 : accepts 8 n3315 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch3315_0
  apply suffixOfSlice12 batch3315_5
  apply suffixOfSlice12 batch3315_6
  apply suffixOfSlice12 batch3315_13
  apply suffixOfSlice12 batch3315_14
  apply suffixOfSlice12 batch3315_16
  apply suffixOfSlice12 batch3315_17
  apply suffixOfSlice12 batch3315_19
  apply suffixOfSlice12 batch3315_20
  apply suffixOfSlice12 batch3315_22
  apply suffixOfSlice12 batch3315_23
  apply suffixOfSlice12 batch3315_30
  exact suffixEnd12 (i := 37) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_0 : childSlice12 (accepts 8) c195 0 1 := sliceOne12 (x := n3315) (by decide +kernel) closed3315
private def n56355 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(17,2)],56355,103152,28,primeAtlas.drop 5⟩
private abbrev c56355 := children 6 n56355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch56355_0 : childSlice12 (accepts 7) c56355 0 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch56355_23 : childSlice12 (accepts 7) c56355 23 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed56355 : accepts 8 n56355 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch56355_0
  apply suffixOfSlice12 batch56355_23
  exact suffixEnd12 (i := 27) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_1 : childSlice12 (accepts 8) c195 1 1 := sliceOne12 (x := n56355) (by decide +kernel) closed56355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_2 : childSlice12 (accepts 8) c195 2 3 := by decide +kernel
private def n3705 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1)],3705,6720,50,primeAtlas.drop 6⟩
private abbrev c3705 := children 6 n3705
private def n85215 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(23,1)],85215,161280,50,primeAtlas.drop 7⟩
private abbrev c85215 := children 5 n85215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_0 : childSlice12 (accepts 6) c85215 0 11 := by decide +kernel
private def n3493815 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(23,1),(41,1)],3493815,6773760,50,primeAtlas.drop 11⟩
private abbrev c3493815 := children 4 n3493815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3493815_0 : childSlice12 (accepts 5) c3493815 0 31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3493815_31 : childSlice12 (accepts 5) c3493815 31 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3493815 : accepts 6 n3493815 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch3493815_0
  apply suffixOfSlice12 batch3493815_31
  exact suffixEnd12 (i := 45) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_11 : childSlice12 (accepts 6) c85215 11 1 := sliceOne12 (x := n3493815) (by decide +kernel) closed3493815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_12 : childSlice12 (accepts 6) c85215 12 2 := by decide +kernel
private def n3664245 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(23,1),(43,1)],3664245,7096320,50,primeAtlas.drop 12⟩
private abbrev c3664245 := children 4 n3664245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3664245_0 : childSlice12 (accepts 5) c3664245 0 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3664245_22 : childSlice12 (accepts 5) c3664245 22 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3664245 : accepts 6 n3664245 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch3664245_0
  apply suffixOfSlice12 batch3664245_22
  exact suffixEnd12 (i := 41) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_14 : childSlice12 (accepts 6) c85215 14 1 := sliceOne12 (x := n3664245) (by decide +kernel) closed3664245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_15 : childSlice12 (accepts 6) c85215 15 2 := by decide +kernel
private def n4005105 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(23,1),(47,1)],4005105,7741440,50,primeAtlas.drop 13⟩
private abbrev c4005105 := children 4 n4005105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4005105_0 : childSlice12 (accepts 5) c4005105 0 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4005105_19 : childSlice12 (accepts 5) c4005105 19 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4005105 : accepts 6 n4005105 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch4005105_0
  apply suffixOfSlice12 batch4005105_19
  exact suffixEnd12 (i := 36) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_17 : childSlice12 (accepts 6) c85215 17 1 := sliceOne12 (x := n4005105) (by decide +kernel) closed4005105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_18 : childSlice12 (accepts 6) c85215 18 2 := by decide +kernel
private def n4516395 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(23,1),(53,1)],4516395,8709120,50,primeAtlas.drop 14⟩
private abbrev c4516395 := children 4 n4516395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4516395_0 : childSlice12 (accepts 5) c4516395 0 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4516395_16 : childSlice12 (accepts 5) c4516395 16 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4516395 : accepts 6 n4516395 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch4516395_0
  apply suffixOfSlice12 batch4516395_16
  exact suffixEnd12 (i := 30) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_20 : childSlice12 (accepts 6) c85215 20 1 := sliceOne12 (x := n4516395) (by decide +kernel) closed4516395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_21 : childSlice12 (accepts 6) c85215 21 1 := by decide +kernel
private def n5027685 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(23,1),(59,1)],5027685,9676800,50,primeAtlas.drop 15⟩
private abbrev c5027685 := children 4 n5027685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5027685_0 : childSlice12 (accepts 5) c5027685 0 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5027685_10 : childSlice12 (accepts 5) c5027685 10 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed5027685 : accepts 6 n5027685 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch5027685_0
  apply suffixOfSlice12 batch5027685_10
  exact suffixEnd12 (i := 26) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_22 : childSlice12 (accepts 6) c85215 22 1 := sliceOne12 (x := n5027685) (by decide +kernel) closed5027685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_23 : childSlice12 (accepts 6) c85215 23 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_26 : childSlice12 (accepts 6) c85215 26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch85215_30 : childSlice12 (accepts 6) c85215 30 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed85215 : accepts 7 n85215 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch85215_0
  apply suffixOfSlice12 batch85215_11
  apply suffixOfSlice12 batch85215_12
  apply suffixOfSlice12 batch85215_14
  apply suffixOfSlice12 batch85215_15
  apply suffixOfSlice12 batch85215_17
  apply suffixOfSlice12 batch85215_18
  apply suffixOfSlice12 batch85215_20
  apply suffixOfSlice12 batch85215_21
  apply suffixOfSlice12 batch85215_22
  apply suffixOfSlice12 batch85215_23
  apply suffixOfSlice12 batch85215_26
  apply suffixOfSlice12 batch85215_30
  exact suffixEnd12 (i := 42) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_0 : childSlice12 (accepts 7) c3705 0 1 := sliceOne12 (x := n85215) (by decide +kernel) closed85215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_1 : childSlice12 (accepts 7) c3705 1 7 := by decide +kernel
private def n114855 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(31,1)],114855,215040,50,primeAtlas.drop 9⟩
private abbrev c114855 := children 5 n114855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch114855_0 : childSlice12 (accepts 6) c114855 0 3 := by decide +kernel
private def n4709055 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(31,1),(41,1)],4709055,9031680,50,primeAtlas.drop 11⟩
private abbrev c4709055 := children 4 n4709055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4709055_0 : childSlice12 (accepts 5) c4709055 0 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4709055_13 : childSlice12 (accepts 5) c4709055 13 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4709055 : accepts 6 n4709055 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch4709055_0
  apply suffixOfSlice12 batch4709055_13
  exact suffixEnd12 (i := 35) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch114855_3 : childSlice12 (accepts 6) c114855 3 1 := sliceOne12 (x := n4709055) (by decide +kernel) closed4709055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch114855_4 : childSlice12 (accepts 6) c114855 4 2 := by decide +kernel
private def n4938765 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(31,1),(43,1)],4938765,9461760,50,primeAtlas.drop 12⟩
private abbrev c4938765 := children 4 n4938765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4938765_0 : childSlice12 (accepts 5) c4938765 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4938765_3 : childSlice12 (accepts 5) c4938765 3 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4938765_14 : childSlice12 (accepts 5) c4938765 14 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4938765 : accepts 6 n4938765 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch4938765_0
  apply suffixOfSlice12 batch4938765_3
  apply suffixOfSlice12 batch4938765_14
  exact suffixEnd12 (i := 31) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch114855_6 : childSlice12 (accepts 6) c114855 6 1 := sliceOne12 (x := n4938765) (by decide +kernel) closed4938765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch114855_7 : childSlice12 (accepts 6) c114855 7 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch114855_12 : childSlice12 (accepts 6) c114855 12 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch114855_14 : childSlice12 (accepts 6) c114855 14 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed114855 : accepts 7 n114855 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch114855_0
  apply suffixOfSlice12 batch114855_3
  apply suffixOfSlice12 batch114855_4
  apply suffixOfSlice12 batch114855_6
  apply suffixOfSlice12 batch114855_7
  apply suffixOfSlice12 batch114855_12
  apply suffixOfSlice12 batch114855_14
  exact suffixEnd12 (i := 29) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_8 : childSlice12 (accepts 7) c3705 8 1 := sliceOne12 (x := n114855) (by decide +kernel) closed114855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_9 : childSlice12 (accepts 7) c3705 9 5 := by decide +kernel
private def n151905 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(41,1)],151905,282240,50,primeAtlas.drop 11⟩
private abbrev c151905 := children 5 n151905
private def n6531915 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(41,1),(43,1)],6531915,12418560,50,primeAtlas.drop 12⟩
private abbrev c6531915 := children 4 n6531915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6531915_0 : childSlice12 (accepts 5) c6531915 0 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6531915_9 : childSlice12 (accepts 5) c6531915 9 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6531915 : accepts 6 n6531915 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch6531915_0
  apply suffixOfSlice12 batch6531915_9
  exact suffixEnd12 (i := 25) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch151905_0 : childSlice12 (accepts 6) c151905 0 1 := sliceOne12 (x := n6531915) (by decide +kernel) closed6531915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch151905_1 : childSlice12 (accepts 6) c151905 1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch151905_5 : childSlice12 (accepts 6) c151905 5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch151905_13 : childSlice12 (accepts 6) c151905 13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed151905 : accepts 7 n151905 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch151905_0
  apply suffixOfSlice12 batch151905_1
  apply suffixOfSlice12 batch151905_5
  apply suffixOfSlice12 batch151905_13
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_14 : childSlice12 (accepts 7) c3705 14 1 := sliceOne12 (x := n151905) (by decide +kernel) closed151905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_15 : childSlice12 (accepts 7) c3705 15 2 := by decide +kernel
private def n159315 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,1),(43,1)],159315,295680,50,primeAtlas.drop 12⟩
private abbrev c159315 := children 5 n159315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch159315_0 : childSlice12 (accepts 6) c159315 0 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch159315_2 : childSlice12 (accepts 6) c159315 2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch159315_12 : childSlice12 (accepts 6) c159315 12 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed159315 : accepts 7 n159315 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch159315_0
  apply suffixOfSlice12 batch159315_2
  apply suffixOfSlice12 batch159315_12
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_17 : childSlice12 (accepts 7) c3705 17 1 := sliceOne12 (x := n159315) (by decide +kernel) closed159315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_18 : childSlice12 (accepts 7) c3705 18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3705_21 : childSlice12 (accepts 7) c3705 21 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3705 : accepts 8 n3705 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch3705_0
  apply suffixOfSlice12 batch3705_1
  apply suffixOfSlice12 batch3705_8
  apply suffixOfSlice12 batch3705_9
  apply suffixOfSlice12 batch3705_14
  apply suffixOfSlice12 batch3705_15
  apply suffixOfSlice12 batch3705_17
  apply suffixOfSlice12 batch3705_18
  apply suffixOfSlice12 batch3705_21
  exact suffixEnd12 (i := 30) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_5 : childSlice12 (accepts 8) c195 5 1 := sliceOne12 (x := n3705) (by decide +kernel) closed3705
private def n70395 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(19,2)],70395,128016,50,primeAtlas.drop 6⟩
private abbrev c70395 := children 6 n70395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch70395_0 : childSlice12 (accepts 7) c70395 0 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch70395_16 : childSlice12 (accepts 7) c70395 16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed70395 : accepts 8 n70395 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch70395_0
  apply suffixOfSlice12 batch70395_16
  exact suffixEnd12 (i := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_6 : childSlice12 (accepts 8) c195 6 1 := sliceOne12 (x := n70395) (by decide +kernel) closed70395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_7 : childSlice12 (accepts 8) c195 7 2 := by decide +kernel
private def n4485 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1)],4485,8064,65,primeAtlas.drop 7⟩
private abbrev c4485 := children 6 n4485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_0 : childSlice12 (accepts 7) c4485 0 4 := by decide +kernel
private def n139035 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1),(31,1)],139035,258048,65,primeAtlas.drop 9⟩
private abbrev c139035 := children 5 n139035
private def n5144295 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1),(31,1),(37,1)],5144295,9805824,65,primeAtlas.drop 10⟩
private abbrev c5144295 := children 4 n5144295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5144295_0 : childSlice12 (accepts 5) c5144295 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5144295_6 : childSlice12 (accepts 5) c5144295 6 29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed5144295 : accepts 6 n5144295 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch5144295_0
  apply suffixOfSlice12 batch5144295_6
  exact suffixEnd12 (i := 35) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch139035_0 : childSlice12 (accepts 6) c139035 0 1 := sliceOne12 (x := n5144295) (by decide +kernel) closed5144295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch139035_1 : childSlice12 (accepts 6) c139035 1 2 := by decide +kernel
private def n5700435 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1),(31,1),(41,1)],5700435,10838016,65,primeAtlas.drop 11⟩
private abbrev c5700435 := children 4 n5700435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5700435_0 : childSlice12 (accepts 5) c5700435 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5700435_6 : childSlice12 (accepts 5) c5700435 6 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed5700435 : accepts 6 n5700435 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch5700435_0
  apply suffixOfSlice12 batch5700435_6
  exact suffixEnd12 (i := 28) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch139035_3 : childSlice12 (accepts 6) c139035 3 1 := sliceOne12 (x := n5700435) (by decide +kernel) closed5700435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch139035_4 : childSlice12 (accepts 6) c139035 4 2 := by decide +kernel
private def n5978505 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1),(31,1),(43,1)],5978505,11354112,65,primeAtlas.drop 12⟩
private abbrev c5978505 := children 4 n5978505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5978505_0 : childSlice12 (accepts 5) c5978505 0 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5978505_21 : childSlice12 (accepts 5) c5978505 21 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed5978505 : accepts 6 n5978505 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch5978505_0
  apply suffixOfSlice12 batch5978505_21
  exact suffixEnd12 (i := 25) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch139035_6 : childSlice12 (accepts 6) c139035 6 1 := sliceOne12 (x := n5978505) (by decide +kernel) closed5978505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch139035_7 : childSlice12 (accepts 6) c139035 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch139035_14 : childSlice12 (accepts 6) c139035 14 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed139035 : accepts 7 n139035 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch139035_0
  apply suffixOfSlice12 batch139035_1
  apply suffixOfSlice12 batch139035_3
  apply suffixOfSlice12 batch139035_4
  apply suffixOfSlice12 batch139035_6
  apply suffixOfSlice12 batch139035_7
  apply suffixOfSlice12 batch139035_14
  exact suffixEnd12 (i := 26) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_4 : childSlice12 (accepts 7) c4485 4 1 := sliceOne12 (x := n139035) (by decide +kernel) closed139035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_5 : childSlice12 (accepts 7) c4485 5 2 := by decide +kernel
private def n165945 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1),(37,1)],165945,306432,65,primeAtlas.drop 10⟩
private abbrev c165945 := children 5 n165945
private def n6803745 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1),(37,1),(41,1)],6803745,12870144,65,primeAtlas.drop 11⟩
private abbrev c6803745 := children 4 n6803745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6803745_0 : childSlice12 (accepts 5) c6803745 0 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6803745_10 : childSlice12 (accepts 5) c6803745 10 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6803745 : accepts 6 n6803745 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch6803745_0
  apply suffixOfSlice12 batch6803745_10
  exact suffixEnd12 (i := 26) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch165945_0 : childSlice12 (accepts 6) c165945 0 1 := sliceOne12 (x := n6803745) (by decide +kernel) closed6803745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch165945_1 : childSlice12 (accepts 6) c165945 1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch165945_6 : childSlice12 (accepts 6) c165945 6 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed165945 : accepts 7 n165945 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch165945_0
  apply suffixOfSlice12 batch165945_1
  apply suffixOfSlice12 batch165945_6
  exact suffixEnd12 (i := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_7 : childSlice12 (accepts 7) c4485 7 1 := sliceOne12 (x := n165945) (by decide +kernel) closed165945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_8 : childSlice12 (accepts 7) c4485 8 2 := by decide +kernel
private def n183885 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(23,1),(41,1)],183885,338688,65,primeAtlas.drop 11⟩
private abbrev c183885 := children 5 n183885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch183885_0 : childSlice12 (accepts 6) c183885 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch183885_3 : childSlice12 (accepts 6) c183885 3 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed183885 : accepts 7 n183885 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch183885_0
  apply suffixOfSlice12 batch183885_3
  exact suffixEnd12 (i := 15) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_10 : childSlice12 (accepts 7) c4485 10 1 := sliceOne12 (x := n183885) (by decide +kernel) closed183885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_11 : childSlice12 (accepts 7) c4485 11 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4485_15 : childSlice12 (accepts 7) c4485 15 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4485 : accepts 8 n4485 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch4485_0
  apply suffixOfSlice12 batch4485_4
  apply suffixOfSlice12 batch4485_5
  apply suffixOfSlice12 batch4485_7
  apply suffixOfSlice12 batch4485_8
  apply suffixOfSlice12 batch4485_10
  apply suffixOfSlice12 batch4485_11
  apply suffixOfSlice12 batch4485_15
  exact suffixEnd12 (i := 21) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_9 : childSlice12 (accepts 8) c195 9 1 := sliceOne12 (x := n4485) (by decide +kernel) closed4485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_10 : childSlice12 (accepts 8) c195 10 6 := by decide +kernel
private def n6045 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(31,1)],6045,10752,135,primeAtlas.drop 9⟩
private abbrev c6045 := children 6 n6045
private def n223665 : KernelNode12 := ⟨[(3,1),(5,1),(13,1),(31,1),(37,1)],223665,408576,31,primeAtlas.drop 10⟩
private abbrev c223665 := children 5 n223665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch223665_0 : childSlice12 (accepts 6) c223665 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch223665_8 : childSlice12 (accepts 6) c223665 8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed223665 : accepts 7 n223665 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch223665_0
  apply suffixOfSlice12 batch223665_8
  exact suffixEnd12 (i := 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6045_0 : childSlice12 (accepts 7) c6045 0 1 := sliceOne12 (x := n223665) (by decide +kernel) closed223665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6045_1 : childSlice12 (accepts 7) c6045 1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6045 : accepts 8 n6045 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch6045_0
  apply suffixOfSlice12 batch6045_1
  exact suffixEnd12 (i := 12) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_16 : childSlice12 (accepts 8) c195 16 1 := sliceOne12 (x := n6045) (by decide +kernel) closed6045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_17 : childSlice12 (accepts 8) c195 17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch195_22 : childSlice12 (accepts 8) c195 22 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed195 : accepts 9 n195 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch195_0
  apply suffixOfSlice12 batch195_1
  apply suffixOfSlice12 batch195_2
  apply suffixOfSlice12 batch195_5
  apply suffixOfSlice12 batch195_6
  apply suffixOfSlice12 batch195_7
  apply suffixOfSlice12 batch195_9
  apply suffixOfSlice12 batch195_10
  apply suffixOfSlice12 batch195_16
  apply suffixOfSlice12 batch195_17
  apply suffixOfSlice12 batch195_22
  exact suffixEnd12 (i := 26) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_15 : childSlice12 (accepts 9) c15 15 1 := sliceOne12 (x := n195) (by decide +kernel) closed195
private def n2535 : KernelNode12 := ⟨[(3,1),(5,1),(13,2)],2535,4392,0,primeAtlas.drop 4⟩
private abbrev c2535 := children 7 n2535
private def n43095 : KernelNode12 := ⟨[(3,1),(5,1),(13,2),(17,1)],43095,79056,28,primeAtlas.drop 5⟩
private abbrev c43095 := children 6 n43095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch43095_0 : childSlice12 (accepts 7) c43095 0 26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch43095_26 : childSlice12 (accepts 7) c43095 26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed43095 : accepts 8 n43095 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch43095_0
  apply suffixOfSlice12 batch43095_26
  exact suffixEnd12 (i := 28) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2535_0 : childSlice12 (accepts 8) c2535 0 1 := sliceOne12 (x := n43095) (by decide +kernel) closed43095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2535_1 : childSlice12 (accepts 8) c2535 1 3 := by decide +kernel
private def n48165 : KernelNode12 := ⟨[(3,1),(5,1),(13,2),(19,1)],48165,87840,50,primeAtlas.drop 6⟩
private abbrev c48165 := children 6 n48165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch48165_0 : childSlice12 (accepts 7) c48165 0 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch48165_17 : childSlice12 (accepts 7) c48165 17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed48165 : accepts 8 n48165 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch48165_0
  apply suffixOfSlice12 batch48165_17
  exact suffixEnd12 (i := 22) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2535_4 : childSlice12 (accepts 8) c2535 4 1 := sliceOne12 (x := n48165) (by decide +kernel) closed48165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2535_5 : childSlice12 (accepts 8) c2535 5 2 := by decide +kernel
private def n58305 : KernelNode12 := ⟨[(3,1),(5,1),(13,2),(23,1)],58305,105408,65,primeAtlas.drop 7⟩
private abbrev c58305 := children 6 n58305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch58305_0 : childSlice12 (accepts 7) c58305 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch58305_7 : childSlice12 (accepts 7) c58305 7 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed58305 : accepts 8 n58305 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch58305_0
  apply suffixOfSlice12 batch58305_7
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2535_7 : childSlice12 (accepts 8) c2535 7 1 := sliceOne12 (x := n58305) (by decide +kernel) closed58305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2535_8 : childSlice12 (accepts 8) c2535 8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed2535 : accepts 9 n2535 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch2535_0
  apply suffixOfSlice12 batch2535_1
  apply suffixOfSlice12 batch2535_4
  apply suffixOfSlice12 batch2535_5
  apply suffixOfSlice12 batch2535_7
  apply suffixOfSlice12 batch2535_8
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_16 : childSlice12 (accepts 9) c15 16 1 := sliceOne12 (x := n2535) (by decide +kernel) closed2535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_17 : childSlice12 (accepts 9) c15 17 3 := by decide +kernel
private def n255 : KernelNode12 := ⟨[(3,1),(5,1),(17,1)],255,432,0,primeAtlas.drop 5⟩
private abbrev c255 := children 7 n255
private def n4845 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(19,1)],4845,8640,0,primeAtlas.drop 6⟩
private abbrev c4845 := children 6 n4845
private def n111435 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(19,1),(23,1)],111435,207360,54,primeAtlas.drop 7⟩
private abbrev c111435 := children 5 n111435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_0 : childSlice12 (accepts 6) c111435 0 4 := by decide +kernel
private def n3454485 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(19,1),(23,1),(31,1)],3454485,6635520,54,primeAtlas.drop 9⟩
private abbrev c3454485 := children 4 n3454485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3454485_0 : childSlice12 (accepts 5) c3454485 0 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3454485_12 : childSlice12 (accepts 5) c3454485 12 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3454485_15 : childSlice12 (accepts 5) c3454485 15 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3454485_27 : childSlice12 (accepts 5) c3454485 27 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3454485 : accepts 6 n3454485 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch3454485_0
  apply suffixOfSlice12 batch3454485_12
  apply suffixOfSlice12 batch3454485_15
  apply suffixOfSlice12 batch3454485_27
  exact suffixEnd12 (i := 43) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_4 : childSlice12 (accepts 6) c111435 4 1 := sliceOne12 (x := n3454485) (by decide +kernel) closed3454485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_5 : childSlice12 (accepts 6) c111435 5 6 := by decide +kernel
private def n4568835 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(19,1),(23,1),(41,1)],4568835,8709120,54,primeAtlas.drop 11⟩
private abbrev c4568835 := children 4 n4568835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4568835_0 : childSlice12 (accepts 5) c4568835 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4568835_3 : childSlice12 (accepts 5) c4568835 3 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4568835_6 : childSlice12 (accepts 5) c4568835 6 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4568835_11 : childSlice12 (accepts 5) c4568835 11 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4568835 : accepts 6 n4568835 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch4568835_0
  apply suffixOfSlice12 batch4568835_3
  apply suffixOfSlice12 batch4568835_6
  apply suffixOfSlice12 batch4568835_11
  exact suffixEnd12 (i := 32) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_11 : childSlice12 (accepts 6) c111435 11 1 := sliceOne12 (x := n4568835) (by decide +kernel) closed4568835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_12 : childSlice12 (accepts 6) c111435 12 2 := by decide +kernel
private def n4791705 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(19,1),(23,1),(43,1)],4791705,9123840,54,primeAtlas.drop 12⟩
private abbrev c4791705 := children 4 n4791705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4791705_0 : childSlice12 (accepts 5) c4791705 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4791705_3 : childSlice12 (accepts 5) c4791705 3 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4791705_16 : childSlice12 (accepts 5) c4791705 16 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4791705 : accepts 6 n4791705 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch4791705_0
  apply suffixOfSlice12 batch4791705_3
  apply suffixOfSlice12 batch4791705_16
  exact suffixEnd12 (i := 28) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_14 : childSlice12 (accepts 6) c111435 14 1 := sliceOne12 (x := n4791705) (by decide +kernel) closed4791705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_15 : childSlice12 (accepts 6) c111435 15 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_20 : childSlice12 (accepts 6) c111435 20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch111435_24 : childSlice12 (accepts 6) c111435 24 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed111435 : accepts 7 n111435 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch111435_0
  apply suffixOfSlice12 batch111435_4
  apply suffixOfSlice12 batch111435_5
  apply suffixOfSlice12 batch111435_11
  apply suffixOfSlice12 batch111435_12
  apply suffixOfSlice12 batch111435_14
  apply suffixOfSlice12 batch111435_15
  apply suffixOfSlice12 batch111435_20
  apply suffixOfSlice12 batch111435_24
  exact suffixEnd12 (i := 34) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4845_0 : childSlice12 (accepts 7) c4845 0 1 := sliceOne12 (x := n111435) (by decide +kernel) closed111435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4845_1 : childSlice12 (accepts 7) c4845 1 6 := by decide +kernel
private def n150195 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(19,1),(31,1)],150195,276480,31,primeAtlas.drop 9⟩
private abbrev c150195 := children 5 n150195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch150195_0 : childSlice12 (accepts 6) c150195 0 3 := by decide +kernel
private def n6157995 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(19,1),(31,1),(41,1)],6157995,11612160,31,primeAtlas.drop 11⟩
private abbrev c6157995 := children 4 n6157995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6157995_0 : childSlice12 (accepts 5) c6157995 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6157995_6 : childSlice12 (accepts 5) c6157995 6 18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6157995 : accepts 6 n6157995 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch6157995_0
  apply suffixOfSlice12 batch6157995_6
  exact suffixEnd12 (i := 24) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch150195_3 : childSlice12 (accepts 6) c150195 3 1 := sliceOne12 (x := n6157995) (by decide +kernel) closed6157995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch150195_4 : childSlice12 (accepts 6) c150195 4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch150195_11 : childSlice12 (accepts 6) c150195 11 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed150195 : accepts 7 n150195 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch150195_0
  apply suffixOfSlice12 batch150195_3
  apply suffixOfSlice12 batch150195_4
  apply suffixOfSlice12 batch150195_11
  exact suffixEnd12 (i := 21) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4845_7 : childSlice12 (accepts 7) c4845 7 1 := sliceOne12 (x := n150195) (by decide +kernel) closed150195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4845_8 : childSlice12 (accepts 7) c4845 8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4845_15 : childSlice12 (accepts 7) c4845 15 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4845 : accepts 8 n4845 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch4845_0
  apply suffixOfSlice12 batch4845_1
  apply suffixOfSlice12 batch4845_7
  apply suffixOfSlice12 batch4845_8
  apply suffixOfSlice12 batch4845_15
  exact suffixEnd12 (i := 22) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch255_0 : childSlice12 (accepts 8) c255 0 1 := sliceOne12 (x := n4845) (by decide +kernel) closed4845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch255_1 : childSlice12 (accepts 8) c255 1 3 := by decide +kernel
private def n5865 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(23,1)],5865,10368,82,primeAtlas.drop 7⟩
private abbrev c5865 := children 6 n5865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5865_0 : childSlice12 (accepts 7) c5865 0 3 := by decide +kernel
private def n181815 : KernelNode12 := ⟨[(3,1),(5,1),(17,1),(23,1),(31,1)],181815,331776,82,primeAtlas.drop 9⟩
private abbrev c181815 := children 5 n181815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch181815_0 : childSlice12 (accepts 6) c181815 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch181815_3 : childSlice12 (accepts 6) c181815 3 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch181815_16 : childSlice12 (accepts 6) c181815 16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed181815 : accepts 7 n181815 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch181815_0
  apply suffixOfSlice12 batch181815_3
  apply suffixOfSlice12 batch181815_16
  exact suffixEnd12 (i := 17) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5865_3 : childSlice12 (accepts 7) c5865 3 1 := sliceOne12 (x := n181815) (by decide +kernel) closed181815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5865_4 : childSlice12 (accepts 7) c5865 4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5865_9 : childSlice12 (accepts 7) c5865 9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed5865 : accepts 8 n5865 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch5865_0
  apply suffixOfSlice12 batch5865_3
  apply suffixOfSlice12 batch5865_4
  apply suffixOfSlice12 batch5865_9
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch255_4 : childSlice12 (accepts 8) c255 4 1 := sliceOne12 (x := n5865) (by decide +kernel) closed5865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch255_5 : childSlice12 (accepts 8) c255 5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch255_11 : childSlice12 (accepts 8) c255 11 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed255 : accepts 9 n255 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch255_0
  apply suffixOfSlice12 batch255_1
  apply suffixOfSlice12 batch255_4
  apply suffixOfSlice12 batch255_5
  apply suffixOfSlice12 batch255_11
  exact suffixEnd12 (i := 17) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_20 : childSlice12 (accepts 9) c15 20 1 := sliceOne12 (x := n255) (by decide +kernel) closed255
private def n4335 : KernelNode12 := ⟨[(3,1),(5,1),(17,2)],4335,7368,0,primeAtlas.drop 5⟩
private abbrev c4335 := children 7 n4335
private def n82365 : KernelNode12 := ⟨[(3,1),(5,1),(17,2),(19,1)],82365,147360,0,primeAtlas.drop 6⟩
private abbrev c82365 := children 6 n82365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch82365_0 : childSlice12 (accepts 7) c82365 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch82365_6 : childSlice12 (accepts 7) c82365 6 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed82365 : accepts 8 n82365 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch82365_0
  apply suffixOfSlice12 batch82365_6
  exact suffixEnd12 (i := 18) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4335_0 : childSlice12 (accepts 8) c4335 0 1 := sliceOne12 (x := n82365) (by decide +kernel) closed82365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4335_1 : childSlice12 (accepts 8) c4335 1 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4335 : accepts 9 n4335 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch4335_0
  apply suffixOfSlice12 batch4335_1
  exact suffixEnd12 (i := 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_21 : childSlice12 (accepts 9) c15 21 1 := sliceOne12 (x := n4335) (by decide +kernel) closed4335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_22 : childSlice12 (accepts 9) c15 22 2 := by decide +kernel
private def n285 : KernelNode12 := ⟨[(3,1),(5,1),(19,1)],285,480,0,primeAtlas.drop 6⟩
private abbrev c285 := children 7 n285
private def n6555 : KernelNode12 := ⟨[(3,1),(5,1),(19,1),(23,1)],6555,11520,0,primeAtlas.drop 7⟩
private abbrev c6555 := children 6 n6555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6555_0 : childSlice12 (accepts 7) c6555 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6555_7 : childSlice12 (accepts 7) c6555 7 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6555 : accepts 8 n6555 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch6555_0
  apply suffixOfSlice12 batch6555_7
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch285_0 : childSlice12 (accepts 8) c285 0 1 := sliceOne12 (x := n6555) (by decide +kernel) closed6555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch285_1 : childSlice12 (accepts 8) c285 1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed285 : accepts 9 n285 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch285_0
  apply suffixOfSlice12 batch285_1
  exact suffixEnd12 (i := 12) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_24 : childSlice12 (accepts 9) c15 24 1 := sliceOne12 (x := n285) (by decide +kernel) closed285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_25 : childSlice12 (accepts 9) c15 25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch15_30 : childSlice12 (accepts 9) c15 30 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed15 : accepts 10 n15 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch15_0
  apply suffixOfSlice12 batch15_9
  apply suffixOfSlice12 batch15_15
  apply suffixOfSlice12 batch15_16
  apply suffixOfSlice12 batch15_17
  apply suffixOfSlice12 batch15_20
  apply suffixOfSlice12 batch15_21
  apply suffixOfSlice12 batch15_22
  apply suffixOfSlice12 batch15_24
  apply suffixOfSlice12 batch15_25
  apply suffixOfSlice12 batch15_30
  exact suffixEnd12 (i := 34) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_0 : childSlice12 (accepts 10) c3 0 1 := sliceOne12 (x := n15) (by decide +kernel) closed15
private def n75 : KernelNode12 := ⟨[(3,1),(5,2)],75,124,0,primeAtlas.drop 1⟩
private abbrev c75 := children 8 n75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch75_0 : childSlice12 (accepts 9) c75 0 14 := by decide +kernel
private def n975 : KernelNode12 := ⟨[(3,1),(5,2),(13,1)],975,1736,0,primeAtlas.drop 4⟩
private abbrev c975 := children 7 n975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch975_0 : childSlice12 (accepts 8) c975 0 8 := by decide +kernel
private def n22425 : KernelNode12 := ⟨[(3,1),(5,2),(13,1),(23,1)],22425,41664,65,primeAtlas.drop 7⟩
private abbrev c22425 := children 6 n22425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch22425_0 : childSlice12 (accepts 7) c22425 0 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch22425_21 : childSlice12 (accepts 7) c22425 21 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed22425 : accepts 8 n22425 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch22425_0
  apply suffixOfSlice12 batch22425_21
  exact suffixEnd12 (i := 25) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch975_8 : childSlice12 (accepts 8) c975 8 1 := sliceOne12 (x := n22425) (by decide +kernel) closed22425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch975_9 : childSlice12 (accepts 8) c975 9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch975_18 : childSlice12 (accepts 8) c975 18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed975 : accepts 9 n975 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch975_0
  apply suffixOfSlice12 batch975_8
  apply suffixOfSlice12 batch975_9
  apply suffixOfSlice12 batch975_18
  exact suffixEnd12 (i := 26) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch75_14 : childSlice12 (accepts 9) c75 14 1 := sliceOne12 (x := n975) (by decide +kernel) closed975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch75_15 : childSlice12 (accepts 9) c75 15 4 := by decide +kernel
private def n1275 : KernelNode12 := ⟨[(3,1),(5,2),(17,1)],1275,2232,0,primeAtlas.drop 5⟩
private abbrev c1275 := children 7 n1275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1275_0 : childSlice12 (accepts 8) c1275 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1275_4 : childSlice12 (accepts 8) c1275 4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1275_7 : childSlice12 (accepts 8) c1275 7 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1275 : accepts 9 n1275 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch1275_0
  apply suffixOfSlice12 batch1275_4
  apply suffixOfSlice12 batch1275_7
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch75_19 : childSlice12 (accepts 9) c75 19 1 := sliceOne12 (x := n1275) (by decide +kernel) closed1275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch75_20 : childSlice12 (accepts 9) c75 20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch75_26 : childSlice12 (accepts 9) c75 26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed75 : accepts 10 n75 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch75_0
  apply suffixOfSlice12 batch75_14
  apply suffixOfSlice12 batch75_15
  apply suffixOfSlice12 batch75_19
  apply suffixOfSlice12 batch75_20
  apply suffixOfSlice12 batch75_26
  exact suffixEnd12 (i := 35) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_1 : childSlice12 (accepts 10) c3 1 1 := sliceOne12 (x := n75) (by decide +kernel) closed75
private def n375 : KernelNode12 := ⟨[(3,1),(5,3)],375,624,0,primeAtlas.drop 1⟩
private abbrev c375 := children 8 n375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch375_0 : childSlice12 (accepts 9) c375 0 16 := by decide +kernel
private def n6375 : KernelNode12 := ⟨[(3,1),(5,3),(17,1)],6375,11232,0,primeAtlas.drop 5⟩
private abbrev c6375 := children 7 n6375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6375_0 : childSlice12 (accepts 8) c6375 0 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6375_12 : childSlice12 (accepts 8) c6375 12 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6375 : accepts 9 n6375 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch6375_0
  apply suffixOfSlice12 batch6375_12
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch375_16 : childSlice12 (accepts 9) c375 16 1 := sliceOne12 (x := n6375) (by decide +kernel) closed6375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch375_17 : childSlice12 (accepts 9) c375 17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch375_24 : childSlice12 (accepts 9) c375 24 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed375 : accepts 10 n375 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch375_0
  apply suffixOfSlice12 batch375_16
  apply suffixOfSlice12 batch375_17
  apply suffixOfSlice12 batch375_24
  exact suffixEnd12 (i := 28) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_2 : childSlice12 (accepts 10) c3 2 1 := sliceOne12 (x := n375) (by decide +kernel) closed375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_3 : childSlice12 (accepts 10) c3 3 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_4 : childSlice12 (accepts 10) c3 4 6 := by decide +kernel
private def n21 : KernelNode12 := ⟨[(3,1),(7,1)],21,32,0,primeAtlas.drop 2⟩
private abbrev c21 := children 8 n21
private def n231 : KernelNode12 := ⟨[(3,1),(7,1),(11,1)],231,384,0,primeAtlas.drop 3⟩
private abbrev c231 := children 7 n231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_0 : childSlice12 (accepts 8) c231 0 1 := by decide +kernel
private def n39039 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(13,2)],39039,70272,31,primeAtlas.drop 4⟩
private abbrev c39039 := children 6 n39039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch39039_0 : childSlice12 (accepts 7) c39039 0 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch39039_11 : childSlice12 (accepts 7) c39039 11 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch39039_14 : childSlice12 (accepts 7) c39039 14 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed39039 : accepts 8 n39039 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch39039_0
  apply suffixOfSlice12 batch39039_11
  apply suffixOfSlice12 batch39039_14
  exact suffixEnd12 (i := 29) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_1 : childSlice12 (accepts 8) c231 1 1 := sliceOne12 (x := n39039) (by decide +kernel) closed39039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_2 : childSlice12 (accepts 8) c231 2 4 := by decide +kernel
private def n3927 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1)],3927,6912,68,primeAtlas.drop 5⟩
private abbrev c3927 := children 6 n3927
private def n74613 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(19,1)],74613,138240,68,primeAtlas.drop 6⟩
private abbrev c74613 := children 5 n74613
private def n1716099 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(19,1),(23,1)],1716099,3317760,68,primeAtlas.drop 7⟩
private abbrev c1716099 := children 4 n1716099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1716099_0 : childSlice12 (accepts 5) c1716099 0 29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1716099_29 : childSlice12 (accepts 5) c1716099 29 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1716099_45 : childSlice12 (accepts 5) c1716099 45 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1716099 : accepts 6 n1716099 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch1716099_0
  apply suffixOfSlice12 batch1716099_29
  apply suffixOfSlice12 batch1716099_45
  exact suffixEnd12 (i := 58) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch74613_0 : childSlice12 (accepts 6) c74613 0 1 := sliceOne12 (x := n1716099) (by decide +kernel) closed1716099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch74613_1 : childSlice12 (accepts 6) c74613 1 3 := by decide +kernel
private def n2163777 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(19,1),(29,1)],2163777,4147200,68,primeAtlas.drop 8⟩
private abbrev c2163777 := children 4 n2163777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2163777_0 : childSlice12 (accepts 5) c2163777 0 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2163777_16 : childSlice12 (accepts 5) c2163777 16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2163777_19 : childSlice12 (accepts 5) c2163777 19 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2163777_22 : childSlice12 (accepts 5) c2163777 22 26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed2163777 : accepts 6 n2163777 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch2163777_0
  apply suffixOfSlice12 batch2163777_16
  apply suffixOfSlice12 batch2163777_19
  apply suffixOfSlice12 batch2163777_22
  exact suffixEnd12 (i := 48) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch74613_4 : childSlice12 (accepts 6) c74613 4 1 := sliceOne12 (x := n2163777) (by decide +kernel) closed2163777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch74613_5 : childSlice12 (accepts 6) c74613 5 3 := by decide +kernel
private def n2313003 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(19,1),(31,1)],2313003,4423680,68,primeAtlas.drop 9⟩
private abbrev c2313003 := children 4 n2313003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2313003_0 : childSlice12 (accepts 5) c2313003 0 9 := by decide +kernel
private def n108711141 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(19,1),(31,1),(47,1)],108711141,212336640,68,primeAtlas.drop 13⟩
private abbrev c108711141 := children 3 n108711141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch108711141_0 : childSlice12 (accepts 4) c108711141 0 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch108711141_42 : childSlice12 (accepts 4) c108711141 42 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed108711141 : accepts 5 n108711141 = true := by
  apply nodeOfSuffix12 (r := 3) (by decide +kernel)
  apply suffixOfSlice12 batch108711141_0
  apply suffixOfSlice12 batch108711141_42
  exact suffixEnd12 (i := 50) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2313003_9 : childSlice12 (accepts 5) c2313003 9 1 := sliceOne12 (x := n108711141) (by decide +kernel) closed108711141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2313003_10 : childSlice12 (accepts 5) c2313003 10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2313003_15 : childSlice12 (accepts 5) c2313003 15 28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed2313003 : accepts 6 n2313003 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch2313003_0
  apply suffixOfSlice12 batch2313003_9
  apply suffixOfSlice12 batch2313003_10
  apply suffixOfSlice12 batch2313003_15
  exact suffixEnd12 (i := 43) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch74613_8 : childSlice12 (accepts 6) c74613 8 1 := sliceOne12 (x := n2313003) (by decide +kernel) closed2313003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch74613_9 : childSlice12 (accepts 6) c74613 9 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch74613_24 : childSlice12 (accepts 6) c74613 24 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed74613 : accepts 7 n74613 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch74613_0
  apply suffixOfSlice12 batch74613_1
  apply suffixOfSlice12 batch74613_4
  apply suffixOfSlice12 batch74613_5
  apply suffixOfSlice12 batch74613_8
  apply suffixOfSlice12 batch74613_9
  apply suffixOfSlice12 batch74613_24
  exact suffixEnd12 (i := 36) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3927_0 : childSlice12 (accepts 7) c3927 0 1 := sliceOne12 (x := n74613) (by decide +kernel) closed74613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3927_1 : childSlice12 (accepts 7) c3927 1 4 := by decide +kernel
private def n90321 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1)],90321,165888,68,primeAtlas.drop 7⟩
private abbrev c90321 := children 5 n90321
private def n2619309 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(29,1)],2619309,4976640,68,primeAtlas.drop 8⟩
private abbrev c2619309 := children 4 n2619309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2619309_0 : childSlice12 (accepts 5) c2619309 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2619309_4 : childSlice12 (accepts 5) c2619309 4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2619309_13 : childSlice12 (accepts 5) c2619309 13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2619309_16 : childSlice12 (accepts 5) c2619309 16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2619309_19 : childSlice12 (accepts 5) c2619309 19 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed2619309 : accepts 6 n2619309 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch2619309_0
  apply suffixOfSlice12 batch2619309_4
  apply suffixOfSlice12 batch2619309_13
  apply suffixOfSlice12 batch2619309_16
  apply suffixOfSlice12 batch2619309_19
  exact suffixEnd12 (i := 42) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90321_0 : childSlice12 (accepts 6) c90321 0 1 := sliceOne12 (x := n2619309) (by decide +kernel) closed2619309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90321_1 : childSlice12 (accepts 6) c90321 1 3 := by decide +kernel
private def n2799951 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(31,1)],2799951,5308416,68,primeAtlas.drop 9⟩
private abbrev c2799951 := children 4 n2799951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2799951_0 : childSlice12 (accepts 5) c2799951 0 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2799951_9 : childSlice12 (accepts 5) c2799951 9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2799951_15 : childSlice12 (accepts 5) c2799951 15 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed2799951 : accepts 6 n2799951 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch2799951_0
  apply suffixOfSlice12 batch2799951_9
  apply suffixOfSlice12 batch2799951_15
  exact suffixEnd12 (i := 36) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90321_4 : childSlice12 (accepts 6) c90321 4 1 := sliceOne12 (x := n2799951) (by decide +kernel) closed2799951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90321_5 : childSlice12 (accepts 6) c90321 5 3 := by decide +kernel
private def n3341877 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(23,1),(37,1)],3341877,6303744,68,primeAtlas.drop 10⟩
private abbrev c3341877 := children 4 n3341877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3341877_0 : childSlice12 (accepts 5) c3341877 0 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3341877_14 : childSlice12 (accepts 5) c3341877 14 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3341877 : accepts 6 n3341877 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch3341877_0
  apply suffixOfSlice12 batch3341877_14
  exact suffixEnd12 (i := 28) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90321_8 : childSlice12 (accepts 6) c90321 8 1 := sliceOne12 (x := n3341877) (by decide +kernel) closed3341877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90321_9 : childSlice12 (accepts 6) c90321 9 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed90321 : accepts 7 n90321 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch90321_0
  apply suffixOfSlice12 batch90321_1
  apply suffixOfSlice12 batch90321_4
  apply suffixOfSlice12 batch90321_5
  apply suffixOfSlice12 batch90321_8
  apply suffixOfSlice12 batch90321_9
  exact suffixEnd12 (i := 28) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3927_5 : childSlice12 (accepts 7) c3927 5 1 := sliceOne12 (x := n90321) (by decide +kernel) closed90321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3927_6 : childSlice12 (accepts 7) c3927 6 3 := by decide +kernel
private def n113883 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1)],113883,207360,68,primeAtlas.drop 8⟩
private abbrev c113883 := children 5 n113883
private def n3530373 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,1),(29,1),(31,1)],3530373,6635520,68,primeAtlas.drop 9⟩
private abbrev c3530373 := children 4 n3530373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3530373_0 : childSlice12 (accepts 5) c3530373 0 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3530373_9 : childSlice12 (accepts 5) c3530373 9 20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3530373 : accepts 6 n3530373 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch3530373_0
  apply suffixOfSlice12 batch3530373_9
  exact suffixEnd12 (i := 29) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch113883_0 : childSlice12 (accepts 6) c113883 0 1 := sliceOne12 (x := n3530373) (by decide +kernel) closed3530373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch113883_1 : childSlice12 (accepts 6) c113883 1 20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed113883 : accepts 7 n113883 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch113883_0
  apply suffixOfSlice12 batch113883_1
  exact suffixEnd12 (i := 21) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3927_9 : childSlice12 (accepts 7) c3927 9 1 := sliceOne12 (x := n113883) (by decide +kernel) closed113883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3927_10 : childSlice12 (accepts 7) c3927 10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3927_16 : childSlice12 (accepts 7) c3927 16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3927 : accepts 8 n3927 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch3927_0
  apply suffixOfSlice12 batch3927_1
  apply suffixOfSlice12 batch3927_5
  apply suffixOfSlice12 batch3927_6
  apply suffixOfSlice12 batch3927_9
  apply suffixOfSlice12 batch3927_10
  apply suffixOfSlice12 batch3927_16
  exact suffixEnd12 (i := 27) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_6 : childSlice12 (accepts 8) c231 6 1 := sliceOne12 (x := n3927) (by decide +kernel) closed3927
private def n66759 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(17,2)],66759,117888,68,primeAtlas.drop 5⟩
private abbrev c66759 := children 6 n66759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch66759_0 : childSlice12 (accepts 7) c66759 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch66759_4 : childSlice12 (accepts 7) c66759 4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch66759_7 : childSlice12 (accepts 7) c66759 7 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed66759 : accepts 8 n66759 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch66759_0
  apply suffixOfSlice12 batch66759_4
  apply suffixOfSlice12 batch66759_7
  exact suffixEnd12 (i := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_7 : childSlice12 (accepts 8) c231 7 1 := sliceOne12 (x := n66759) (by decide +kernel) closed66759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_8 : childSlice12 (accepts 8) c231 8 3 := by decide +kernel
private def n4389 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(19,1)],4389,7680,50,primeAtlas.drop 6⟩
private abbrev c4389 := children 6 n4389
private def n100947 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1)],100947,184320,50,primeAtlas.drop 7⟩
private abbrev c100947 := children 5 n100947
private def n2927463 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(29,1)],2927463,5529600,50,primeAtlas.drop 8⟩
private abbrev c2927463 := children 4 n2927463
private def n90751353 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(29,1),(31,1)],90751353,176947200,50,primeAtlas.drop 9⟩
private abbrev c90751353 := children 3 n90751353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90751353_0 : childSlice12 (accepts 4) c90751353 0 25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch90751353_25 : childSlice12 (accepts 4) c90751353 25 33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed90751353 : accepts 5 n90751353 = true := by
  apply nodeOfSuffix12 (r := 3) (by decide +kernel)
  apply suffixOfSlice12 batch90751353_0
  apply suffixOfSlice12 batch90751353_25
  exact suffixEnd12 (i := 58) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2927463_0 : childSlice12 (accepts 5) c2927463 0 1 := sliceOne12 (x := n90751353) (by decide +kernel) closed90751353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2927463_1 : childSlice12 (accepts 5) c2927463 1 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch2927463_16 : childSlice12 (accepts 5) c2927463 16 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed2927463 : accepts 6 n2927463 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch2927463_0
  apply suffixOfSlice12 batch2927463_1
  apply suffixOfSlice12 batch2927463_16
  exact suffixEnd12 (i := 37) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch100947_0 : childSlice12 (accepts 6) c100947 0 1 := sliceOne12 (x := n2927463) (by decide +kernel) closed2927463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch100947_1 : childSlice12 (accepts 6) c100947 1 3 := by decide +kernel
private def n3129357 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(19,1),(23,1),(31,1)],3129357,5898240,50,primeAtlas.drop 9⟩
private abbrev c3129357 := children 4 n3129357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3129357_0 : childSlice12 (accepts 5) c3129357 0 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3129357_19 : childSlice12 (accepts 5) c3129357 19 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3129357 : accepts 6 n3129357 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch3129357_0
  apply suffixOfSlice12 batch3129357_19
  exact suffixEnd12 (i := 31) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch100947_4 : childSlice12 (accepts 6) c100947 4 1 := sliceOne12 (x := n3129357) (by decide +kernel) closed3129357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch100947_5 : childSlice12 (accepts 6) c100947 5 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed100947 : accepts 7 n100947 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch100947_0
  apply suffixOfSlice12 batch100947_1
  apply suffixOfSlice12 batch100947_4
  apply suffixOfSlice12 batch100947_5
  exact suffixEnd12 (i := 26) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4389_0 : childSlice12 (accepts 7) c4389 0 1 := sliceOne12 (x := n100947) (by decide +kernel) closed100947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4389_1 : childSlice12 (accepts 7) c4389 1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch4389_8 : childSlice12 (accepts 7) c4389 8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4389 : accepts 8 n4389 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch4389_0
  apply suffixOfSlice12 batch4389_1
  apply suffixOfSlice12 batch4389_8
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_11 : childSlice12 (accepts 8) c231 11 1 := sliceOne12 (x := n4389) (by decide +kernel) closed4389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_12 : childSlice12 (accepts 8) c231 12 3 := by decide +kernel
private def n5313 : KernelNode12 := ⟨[(3,1),(7,1),(11,1),(23,1)],5313,9216,248,primeAtlas.drop 7⟩
private abbrev c5313 := children 6 n5313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5313_0 : childSlice12 (accepts 7) c5313 0 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5313_1 : childSlice12 (accepts 7) c5313 1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed5313 : accepts 8 n5313 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch5313_0
  apply suffixOfSlice12 batch5313_1
  exact suffixEnd12 (i := 12) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_15 : childSlice12 (accepts 8) c231 15 1 := sliceOne12 (x := n5313) (by decide +kernel) closed5313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch231_16 : childSlice12 (accepts 8) c231 16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed231 : accepts 9 n231 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch231_0
  apply suffixOfSlice12 batch231_1
  apply suffixOfSlice12 batch231_2
  apply suffixOfSlice12 batch231_6
  apply suffixOfSlice12 batch231_7
  apply suffixOfSlice12 batch231_8
  apply suffixOfSlice12 batch231_11
  apply suffixOfSlice12 batch231_12
  apply suffixOfSlice12 batch231_15
  apply suffixOfSlice12 batch231_16
  exact suffixEnd12 (i := 25) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_0 : childSlice12 (accepts 9) c21 0 1 := sliceOne12 (x := n231) (by decide +kernel) closed231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_1 : childSlice12 (accepts 9) c21 1 1 := by decide +kernel
private def n27951 : KernelNode12 := ⟨[(3,1),(7,1),(11,3)],27951,46848,0,primeAtlas.drop 3⟩
private abbrev c27951 := children 7 n27951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27951_0 : childSlice12 (accepts 8) c27951 0 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27951_10 : childSlice12 (accepts 8) c27951 10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed27951 : accepts 9 n27951 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch27951_0
  apply suffixOfSlice12 batch27951_10
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_2 : childSlice12 (accepts 9) c21 2 1 := sliceOne12 (x := n27951) (by decide +kernel) closed27951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_3 : childSlice12 (accepts 9) c21 3 4 := by decide +kernel
private def n3549 : KernelNode12 := ⟨[(3,1),(7,1),(13,2)],3549,5856,0,primeAtlas.drop 4⟩
private abbrev c3549 := children 7 n3549
private def n60333 : KernelNode12 := ⟨[(3,1),(7,1),(13,2),(17,1)],60333,105408,37,primeAtlas.drop 5⟩
private abbrev c60333 := children 6 n60333
private def n1146327 : KernelNode12 := ⟨[(3,1),(7,1),(13,2),(17,1),(19,1)],1146327,2108160,37,primeAtlas.drop 6⟩
private abbrev c1146327 := children 5 n1146327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1146327_0 : childSlice12 (accepts 6) c1146327 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1146327_7 : childSlice12 (accepts 6) c1146327 7 20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1146327 : accepts 7 n1146327 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch1146327_0
  apply suffixOfSlice12 batch1146327_7
  exact suffixEnd12 (i := 27) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch60333_0 : childSlice12 (accepts 7) c60333 0 1 := sliceOne12 (x := n1146327) (by decide +kernel) closed1146327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch60333_1 : childSlice12 (accepts 7) c60333 1 3 := by decide +kernel
private def n1387659 : KernelNode12 := ⟨[(3,1),(7,1),(13,2),(17,1),(23,1)],1387659,2529792,37,primeAtlas.drop 7⟩
private abbrev c1387659 := children 5 n1387659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1387659_0 : childSlice12 (accepts 6) c1387659 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1387659_6 : childSlice12 (accepts 6) c1387659 6 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1387659 : accepts 7 n1387659 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch1387659_0
  apply suffixOfSlice12 batch1387659_6
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch60333_4 : childSlice12 (accepts 7) c60333 4 1 := sliceOne12 (x := n1387659) (by decide +kernel) closed1387659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch60333_5 : childSlice12 (accepts 7) c60333 5 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed60333 : accepts 8 n60333 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch60333_0
  apply suffixOfSlice12 batch60333_1
  apply suffixOfSlice12 batch60333_4
  apply suffixOfSlice12 batch60333_5
  exact suffixEnd12 (i := 18) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3549_0 : childSlice12 (accepts 8) c3549 0 1 := sliceOne12 (x := n60333) (by decide +kernel) closed60333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3549_1 : childSlice12 (accepts 8) c3549 1 3 := by decide +kernel
private def n67431 : KernelNode12 := ⟨[(3,1),(7,1),(13,2),(19,1)],67431,117120,19,primeAtlas.drop 6⟩
private abbrev c67431 := children 6 n67431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch67431_0 : childSlice12 (accepts 7) c67431 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch67431_6 : childSlice12 (accepts 7) c67431 6 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed67431 : accepts 8 n67431 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch67431_0
  apply suffixOfSlice12 batch67431_6
  exact suffixEnd12 (i := 12) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3549_4 : childSlice12 (accepts 8) c3549 4 1 := sliceOne12 (x := n67431) (by decide +kernel) closed67431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3549_5 : childSlice12 (accepts 8) c3549 5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3549 : accepts 9 n3549 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch3549_0
  apply suffixOfSlice12 batch3549_1
  apply suffixOfSlice12 batch3549_4
  apply suffixOfSlice12 batch3549_5
  exact suffixEnd12 (i := 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_7 : childSlice12 (accepts 9) c21 7 1 := sliceOne12 (x := n3549) (by decide +kernel) closed3549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_8 : childSlice12 (accepts 9) c21 8 3 := by decide +kernel
private def n357 : KernelNode12 := ⟨[(3,1),(7,1),(17,1)],357,576,0,primeAtlas.drop 5⟩
private abbrev c357 := children 7 n357
private def n6783 : KernelNode12 := ⟨[(3,1),(7,1),(17,1),(19,1)],6783,11520,0,primeAtlas.drop 6⟩
private abbrev c6783 := children 6 n6783
private def n156009 : KernelNode12 := ⟨[(3,1),(7,1),(17,1),(19,1),(23,1)],156009,276480,57,primeAtlas.drop 7⟩
private abbrev c156009 := children 5 n156009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch156009_0 : childSlice12 (accepts 6) c156009 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch156009_4 : childSlice12 (accepts 6) c156009 4 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed156009 : accepts 7 n156009 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch156009_0
  apply suffixOfSlice12 batch156009_4
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6783_0 : childSlice12 (accepts 7) c6783 0 1 := sliceOne12 (x := n156009) (by decide +kernel) closed156009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch6783_1 : childSlice12 (accepts 7) c6783 1 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6783 : accepts 8 n6783 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch6783_0
  apply suffixOfSlice12 batch6783_1
  exact suffixEnd12 (i := 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch357_0 : childSlice12 (accepts 8) c357 0 1 := sliceOne12 (x := n6783) (by decide +kernel) closed6783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch357_1 : childSlice12 (accepts 8) c357 1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed357 : accepts 9 n357 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch357_0
  apply suffixOfSlice12 batch357_1
  exact suffixEnd12 (i := 11) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_11 : childSlice12 (accepts 9) c21 11 1 := sliceOne12 (x := n357) (by decide +kernel) closed357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_12 : childSlice12 (accepts 9) c21 12 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch21_17 : childSlice12 (accepts 9) c21 17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed21 : accepts 10 n21 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch21_0
  apply suffixOfSlice12 batch21_1
  apply suffixOfSlice12 batch21_2
  apply suffixOfSlice12 batch21_3
  apply suffixOfSlice12 batch21_7
  apply suffixOfSlice12 batch21_8
  apply suffixOfSlice12 batch21_11
  apply suffixOfSlice12 batch21_12
  apply suffixOfSlice12 batch21_17
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_10 : childSlice12 (accepts 10) c3 10 1 := sliceOne12 (x := n21) (by decide +kernel) closed21
private def n147 : KernelNode12 := ⟨[(3,1),(7,2)],147,228,0,primeAtlas.drop 2⟩
private abbrev c147 := children 8 n147
private def n1617 : KernelNode12 := ⟨[(3,1),(7,2),(11,1)],1617,2736,0,primeAtlas.drop 3⟩
private abbrev c1617 := children 7 n1617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1617_0 : childSlice12 (accepts 8) c1617 0 5 := by decide +kernel
private def n27489 : KernelNode12 := ⟨[(3,1),(7,2),(11,1),(17,1)],27489,49248,68,primeAtlas.drop 5⟩
private abbrev c27489 := children 6 n27489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27489_0 : childSlice12 (accepts 7) c27489 0 4 := by decide +kernel
private def n632247 : KernelNode12 := ⟨[(3,1),(7,2),(11,1),(17,1),(23,1)],632247,1181952,68,primeAtlas.drop 7⟩
private abbrev c632247 := children 5 n632247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch632247_0 : childSlice12 (accepts 6) c632247 0 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch632247_13 : childSlice12 (accepts 6) c632247 13 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed632247 : accepts 7 n632247 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch632247_0
  apply suffixOfSlice12 batch632247_13
  exact suffixEnd12 (i := 28) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27489_4 : childSlice12 (accepts 7) c27489 4 1 := sliceOne12 (x := n632247) (by decide +kernel) closed632247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27489_5 : childSlice12 (accepts 7) c27489 5 2 := by decide +kernel
private def n797181 : KernelNode12 := ⟨[(3,1),(7,2),(11,1),(17,1),(29,1)],797181,1477440,68,primeAtlas.drop 8⟩
private abbrev c797181 := children 5 n797181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch797181_0 : childSlice12 (accepts 6) c797181 0 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch797181_10 : childSlice12 (accepts 6) c797181 10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed797181 : accepts 7 n797181 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch797181_0
  apply suffixOfSlice12 batch797181_10
  exact suffixEnd12 (i := 21) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27489_7 : childSlice12 (accepts 7) c27489 7 1 := sliceOne12 (x := n797181) (by decide +kernel) closed797181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27489_8 : childSlice12 (accepts 7) c27489 8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27489_19 : childSlice12 (accepts 7) c27489 19 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed27489 : accepts 8 n27489 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch27489_0
  apply suffixOfSlice12 batch27489_4
  apply suffixOfSlice12 batch27489_5
  apply suffixOfSlice12 batch27489_7
  apply suffixOfSlice12 batch27489_8
  apply suffixOfSlice12 batch27489_19
  exact suffixEnd12 (i := 24) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1617_5 : childSlice12 (accepts 8) c1617 5 1 := sliceOne12 (x := n27489) (by decide +kernel) closed27489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1617_6 : childSlice12 (accepts 8) c1617 6 7 := by decide +kernel
private def n37191 : KernelNode12 := ⟨[(3,1),(7,2),(11,1),(23,1)],37191,65664,248,primeAtlas.drop 7⟩
private abbrev c37191 := children 6 n37191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch37191_0 : childSlice12 (accepts 7) c37191 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch37191_3 : childSlice12 (accepts 7) c37191 3 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed37191 : accepts 8 n37191 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch37191_0
  apply suffixOfSlice12 batch37191_3
  exact suffixEnd12 (i := 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1617_13 : childSlice12 (accepts 8) c1617 13 1 := sliceOne12 (x := n37191) (by decide +kernel) closed37191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1617_14 : childSlice12 (accepts 8) c1617 14 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1617 : accepts 9 n1617 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch1617_0
  apply suffixOfSlice12 batch1617_5
  apply suffixOfSlice12 batch1617_6
  apply suffixOfSlice12 batch1617_13
  apply suffixOfSlice12 batch1617_14
  exact suffixEnd12 (i := 23) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch147_0 : childSlice12 (accepts 9) c147 0 1 := sliceOne12 (x := n1617) (by decide +kernel) closed1617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch147_1 : childSlice12 (accepts 9) c147 1 5 := by decide +kernel
private def n24843 : KernelNode12 := ⟨[(3,1),(7,2),(13,2)],24843,41724,0,primeAtlas.drop 4⟩
private abbrev c24843 := children 7 n24843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch24843_0 : childSlice12 (accepts 8) c24843 0 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch24843_10 : childSlice12 (accepts 8) c24843 10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed24843 : accepts 9 n24843 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch24843_0
  apply suffixOfSlice12 batch24843_10
  exact suffixEnd12 (i := 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch147_6 : childSlice12 (accepts 9) c147 6 1 := sliceOne12 (x := n24843) (by decide +kernel) closed24843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch147_7 : childSlice12 (accepts 9) c147 7 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch147_17 : childSlice12 (accepts 9) c147 17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed147 : accepts 10 n147 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch147_0
  apply suffixOfSlice12 batch147_1
  apply suffixOfSlice12 batch147_6
  apply suffixOfSlice12 batch147_7
  apply suffixOfSlice12 batch147_17
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_11 : childSlice12 (accepts 10) c3 11 1 := sliceOne12 (x := n147) (by decide +kernel) closed147
private def n1029 : KernelNode12 := ⟨[(3,1),(7,3)],1029,1600,0,primeAtlas.drop 2⟩
private abbrev c1029 := children 8 n1029
private def n11319 : KernelNode12 := ⟨[(3,1),(7,3),(11,1)],11319,19200,0,primeAtlas.drop 3⟩
private abbrev c11319 := children 7 n11319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch11319_0 : childSlice12 (accepts 8) c11319 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch11319_7 : childSlice12 (accepts 8) c11319 7 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch11319_13 : childSlice12 (accepts 8) c11319 13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed11319 : accepts 9 n11319 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch11319_0
  apply suffixOfSlice12 batch11319_7
  apply suffixOfSlice12 batch11319_13
  exact suffixEnd12 (i := 18) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1029_0 : childSlice12 (accepts 9) c1029 0 1 := sliceOne12 (x := n11319) (by decide +kernel) closed11319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1029_1 : childSlice12 (accepts 9) c1029 1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1029_10 : childSlice12 (accepts 9) c1029 10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1029 : accepts 10 n1029 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch1029_0
  apply suffixOfSlice12 batch1029_1
  apply suffixOfSlice12 batch1029_10
  exact suffixEnd12 (i := 16) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_12 : childSlice12 (accepts 10) c3 12 1 := sliceOne12 (x := n1029) (by decide +kernel) closed1029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_13 : childSlice12 (accepts 10) c3 13 4 := by decide +kernel
private def n33 : KernelNode12 := ⟨[(3,1),(11,1)],33,48,0,primeAtlas.drop 3⟩
private abbrev c33 := children 8 n33
private def n429 : KernelNode12 := ⟨[(3,1),(11,1),(13,1)],429,672,0,primeAtlas.drop 4⟩
private abbrev c429 := children 7 n429
private def n7293 : KernelNode12 := ⟨[(3,1),(11,1),(13,1),(17,1)],7293,12096,0,primeAtlas.drop 5⟩
private abbrev c7293 := children 6 n7293
private def n138567 : KernelNode12 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1)],138567,241920,39,primeAtlas.drop 6⟩
private abbrev c138567 := children 5 n138567
private def n3187041 : KernelNode12 := ⟨[(3,1),(11,1),(13,1),(17,1),(19,1),(23,1)],3187041,5806080,39,primeAtlas.drop 7⟩
private abbrev c3187041 := children 4 n3187041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3187041_0 : childSlice12 (accepts 5) c3187041 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3187041_4 : childSlice12 (accepts 5) c3187041 4 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3187041 : accepts 6 n3187041 = true := by
  apply nodeOfSuffix12 (r := 4) (by decide +kernel)
  apply suffixOfSlice12 batch3187041_0
  apply suffixOfSlice12 batch3187041_4
  exact suffixEnd12 (i := 23) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch138567_0 : childSlice12 (accepts 6) c138567 0 1 := sliceOne12 (x := n3187041) (by decide +kernel) closed3187041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch138567_1 : childSlice12 (accepts 6) c138567 1 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed138567 : accepts 7 n138567 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch138567_0
  apply suffixOfSlice12 batch138567_1
  exact suffixEnd12 (i := 17) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch7293_0 : childSlice12 (accepts 7) c7293 0 1 := sliceOne12 (x := n138567) (by decide +kernel) closed138567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch7293_1 : childSlice12 (accepts 7) c7293 1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch7293_5 : childSlice12 (accepts 7) c7293 5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed7293 : accepts 8 n7293 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch7293_0
  apply suffixOfSlice12 batch7293_1
  apply suffixOfSlice12 batch7293_5
  exact suffixEnd12 (i := 11) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch429_0 : childSlice12 (accepts 8) c429 0 1 := sliceOne12 (x := n7293) (by decide +kernel) closed7293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch429_1 : childSlice12 (accepts 8) c429 1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch429_5 : childSlice12 (accepts 8) c429 5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed429 : accepts 9 n429 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch429_0
  apply suffixOfSlice12 batch429_1
  apply suffixOfSlice12 batch429_5
  exact suffixEnd12 (i := 12) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch33_0 : childSlice12 (accepts 9) c33 0 1 := sliceOne12 (x := n429) (by decide +kernel) closed429
private def n5577 : KernelNode12 := ⟨[(3,1),(11,1),(13,2)],5577,8784,0,primeAtlas.drop 4⟩
private abbrev c5577 := children 7 n5577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5577_0 : childSlice12 (accepts 8) c5577 0 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch5577_1 : childSlice12 (accepts 8) c5577 1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed5577 : accepts 9 n5577 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch5577_0
  apply suffixOfSlice12 batch5577_1
  exact suffixEnd12 (i := 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch33_1 : childSlice12 (accepts 9) c33 1 1 := sliceOne12 (x := n5577) (by decide +kernel) closed5577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch33_2 : childSlice12 (accepts 9) c33 2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed33 : accepts 10 n33 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch33_0
  apply suffixOfSlice12 batch33_1
  apply suffixOfSlice12 batch33_2
  exact suffixEnd12 (i := 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_17 : childSlice12 (accepts 10) c3 17 1 := sliceOne12 (x := n33) (by decide +kernel) closed33
private def n363 : KernelNode12 := ⟨[(3,1),(11,2)],363,532,0,primeAtlas.drop 3⟩
private abbrev c363 := children 8 n363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch363_0 : childSlice12 (accepts 9) c363 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch363_4 : childSlice12 (accepts 9) c363 4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed363 : accepts 10 n363 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch363_0
  apply suffixOfSlice12 batch363_4
  exact suffixEnd12 (i := 7) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_18 : childSlice12 (accepts 10) c3 18 1 := sliceOne12 (x := n363) (by decide +kernel) closed363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_19 : childSlice12 (accepts 10) c3 19 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3_22 : childSlice12 (accepts 10) c3 22 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3 : accepts 11 n3 = true := by
  apply nodeOfSuffix12 (r := 9) (by decide +kernel)
  apply suffixOfSlice12 batch3_0
  apply suffixOfSlice12 batch3_1
  apply suffixOfSlice12 batch3_2
  apply suffixOfSlice12 batch3_3
  apply suffixOfSlice12 batch3_4
  apply suffixOfSlice12 batch3_10
  apply suffixOfSlice12 batch3_11
  apply suffixOfSlice12 batch3_12
  apply suffixOfSlice12 batch3_13
  apply suffixOfSlice12 batch3_17
  apply suffixOfSlice12 batch3_18
  apply suffixOfSlice12 batch3_19
  apply suffixOfSlice12 batch3_22
  exact suffixEnd12 (i := 26) (by decide +kernel)

theorem row1 : rootRow12 S A R 1 = true := closed3

private def n9 : KernelNode12 := ⟨[(3,2)],9,13,0,primeAtlas.drop 0⟩
private abbrev c9 := children 9 n9
private def n45 : KernelNode12 := ⟨[(3,2),(5,1)],45,78,0,primeAtlas.drop 1⟩
private abbrev c45 := children 8 n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch45_0 : childSlice12 (accepts 9) c45 0 26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch45_26 : childSlice12 (accepts 9) c45 26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch45_30 : childSlice12 (accepts 9) c45 30 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed45 : accepts 10 n45 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch45_0
  apply suffixOfSlice12 batch45_26
  apply suffixOfSlice12 batch45_30
  exact suffixEnd12 (i := 32) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch9_0 : childSlice12 (accepts 10) c9 0 1 := sliceOne12 (x := n45) (by decide +kernel) closed45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch9_1 : childSlice12 (accepts 10) c9 1 9 := by decide +kernel
private def n63 : KernelNode12 := ⟨[(3,2),(7,1)],63,104,0,primeAtlas.drop 2⟩
private abbrev c63 := children 8 n63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch63_0 : childSlice12 (accepts 9) c63 0 15 := by decide +kernel
private def n1197 : KernelNode12 := ⟨[(3,2),(7,1),(19,1)],1197,2080,0,primeAtlas.drop 6⟩
private abbrev c1197 := children 7 n1197
private def n27531 : KernelNode12 := ⟨[(3,2),(7,1),(19,1),(23,1)],27531,49920,19,primeAtlas.drop 7⟩
private abbrev c27531 := children 6 n27531
private def n798399 : KernelNode12 := ⟨[(3,2),(7,1),(19,1),(23,1),(29,1)],798399,1497600,19,primeAtlas.drop 8⟩
private abbrev c798399 := children 5 n798399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch798399_0 : childSlice12 (accepts 6) c798399 0 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch798399_10 : childSlice12 (accepts 6) c798399 10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch798399_16 : childSlice12 (accepts 6) c798399 16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed798399 : accepts 7 n798399 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch798399_0
  apply suffixOfSlice12 batch798399_10
  apply suffixOfSlice12 batch798399_16
  exact suffixEnd12 (i := 25) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27531_0 : childSlice12 (accepts 7) c27531 0 1 := sliceOne12 (x := n798399) (by decide +kernel) closed798399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27531_1 : childSlice12 (accepts 7) c27531 1 2 := by decide +kernel
private def n853461 : KernelNode12 := ⟨[(3,2),(7,1),(19,1),(23,1),(31,1)],853461,1597440,19,primeAtlas.drop 9⟩
private abbrev c853461 := children 5 n853461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch853461_0 : childSlice12 (accepts 6) c853461 0 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch853461_11 : childSlice12 (accepts 6) c853461 11 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed853461 : accepts 7 n853461 = true := by
  apply nodeOfSuffix12 (r := 5) (by decide +kernel)
  apply suffixOfSlice12 batch853461_0
  apply suffixOfSlice12 batch853461_11
  exact suffixEnd12 (i := 21) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27531_3 : childSlice12 (accepts 7) c27531 3 1 := sliceOne12 (x := n853461) (by decide +kernel) closed853461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27531_4 : childSlice12 (accepts 7) c27531 4 15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed27531 : accepts 8 n27531 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch27531_0
  apply suffixOfSlice12 batch27531_1
  apply suffixOfSlice12 batch27531_3
  apply suffixOfSlice12 batch27531_4
  exact suffixEnd12 (i := 19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1197_0 : childSlice12 (accepts 8) c1197 0 1 := sliceOne12 (x := n27531) (by decide +kernel) closed27531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1197_1 : childSlice12 (accepts 8) c1197 1 2 := by decide +kernel
private def n34713 : KernelNode12 := ⟨[(3,2),(7,1),(19,1),(29,1)],34713,62400,19,primeAtlas.drop 8⟩
private abbrev c34713 := children 6 n34713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch34713_0 : childSlice12 (accepts 7) c34713 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch34713_7 : childSlice12 (accepts 7) c34713 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed34713 : accepts 8 n34713 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch34713_0
  apply suffixOfSlice12 batch34713_7
  exact suffixEnd12 (i := 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1197_3 : childSlice12 (accepts 8) c1197 3 1 := sliceOne12 (x := n34713) (by decide +kernel) closed34713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1197_4 : childSlice12 (accepts 8) c1197 4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1197 : accepts 9 n1197 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch1197_0
  apply suffixOfSlice12 batch1197_1
  apply suffixOfSlice12 batch1197_3
  apply suffixOfSlice12 batch1197_4
  exact suffixEnd12 (i := 15) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch63_15 : childSlice12 (accepts 9) c63 15 1 := sliceOne12 (x := n1197) (by decide +kernel) closed1197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch63_16 : childSlice12 (accepts 9) c63 16 2 := by decide +kernel
private def n1449 : KernelNode12 := ⟨[(3,2),(7,1),(23,1)],1449,2496,0,primeAtlas.drop 7⟩
private abbrev c1449 := children 7 n1449
private def n42021 : KernelNode12 := ⟨[(3,2),(7,1),(23,1),(29,1)],42021,74880,19,primeAtlas.drop 8⟩
private abbrev c42021 := children 6 n42021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch42021_0 : childSlice12 (accepts 7) c42021 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch42021_3 : childSlice12 (accepts 7) c42021 3 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed42021 : accepts 8 n42021 = true := by
  apply nodeOfSuffix12 (r := 6) (by decide +kernel)
  apply suffixOfSlice12 batch42021_0
  apply suffixOfSlice12 batch42021_3
  exact suffixEnd12 (i := 13) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1449_0 : childSlice12 (accepts 8) c1449 0 1 := sliceOne12 (x := n42021) (by decide +kernel) closed42021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch1449_1 : childSlice12 (accepts 8) c1449 1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1449 : accepts 9 n1449 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch1449_0
  apply suffixOfSlice12 batch1449_1
  exact suffixEnd12 (i := 11) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch63_18 : childSlice12 (accepts 9) c63 18 1 := sliceOne12 (x := n1449) (by decide +kernel) closed1449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch63_19 : childSlice12 (accepts 9) c63 19 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed63 : accepts 10 n63 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch63_0
  apply suffixOfSlice12 batch63_15
  apply suffixOfSlice12 batch63_16
  apply suffixOfSlice12 batch63_18
  apply suffixOfSlice12 batch63_19
  exact suffixEnd12 (i := 27) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch9_10 : childSlice12 (accepts 10) c9 10 1 := sliceOne12 (x := n63) (by decide +kernel) closed63
private def n441 : KernelNode12 := ⟨[(3,2),(7,2)],441,741,0,primeAtlas.drop 2⟩
private abbrev c441 := children 8 n441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch441_0 : childSlice12 (accepts 9) c441 0 15 := by decide +kernel
private def n10143 : KernelNode12 := ⟨[(3,2),(7,2),(23,1)],10143,17784,0,primeAtlas.drop 7⟩
private abbrev c10143 := children 7 n10143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch10143_0 : childSlice12 (accepts 8) c10143 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch10143_6 : childSlice12 (accepts 8) c10143 6 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed10143 : accepts 9 n10143 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch10143_0
  apply suffixOfSlice12 batch10143_6
  exact suffixEnd12 (i := 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch441_15 : childSlice12 (accepts 9) c441 15 1 := sliceOne12 (x := n10143) (by decide +kernel) closed10143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch441_16 : childSlice12 (accepts 9) c441 16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed441 : accepts 10 n441 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch441_0
  apply suffixOfSlice12 batch441_15
  apply suffixOfSlice12 batch441_16
  exact suffixEnd12 (i := 22) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch9_11 : childSlice12 (accepts 10) c9 11 1 := sliceOne12 (x := n441) (by decide +kernel) closed441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch9_12 : childSlice12 (accepts 10) c9 12 5 := by decide +kernel
private def n99 : KernelNode12 := ⟨[(3,2),(11,1)],99,156,0,primeAtlas.drop 3⟩
private abbrev c99 := children 8 n99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch99_0 : childSlice12 (accepts 9) c99 0 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch99_9 : childSlice12 (accepts 9) c99 9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch99_12 : childSlice12 (accepts 9) c99 12 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed99 : accepts 10 n99 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch99_0
  apply suffixOfSlice12 batch99_9
  apply suffixOfSlice12 batch99_12
  exact suffixEnd12 (i := 15) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch9_17 : childSlice12 (accepts 10) c9 17 1 := sliceOne12 (x := n99) (by decide +kernel) closed99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch9_18 : childSlice12 (accepts 10) c9 18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed9 : accepts 11 n9 = true := by
  apply nodeOfSuffix12 (r := 9) (by decide +kernel)
  apply suffixOfSlice12 batch9_0
  apply suffixOfSlice12 batch9_1
  apply suffixOfSlice12 batch9_10
  apply suffixOfSlice12 batch9_11
  apply suffixOfSlice12 batch9_12
  apply suffixOfSlice12 batch9_17
  apply suffixOfSlice12 batch9_18
  exact suffixEnd12 (i := 29) (by decide +kernel)

theorem row2 : rootRow12 S A R 2 = true := closed9

private def n27 : KernelNode12 := ⟨[(3,3)],27,40,0,primeAtlas.drop 0⟩
private abbrev c27 := children 9 n27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27_0 : childSlice12 (accepts 10) c27 0 9 := by decide +kernel
private def n189 : KernelNode12 := ⟨[(3,3),(7,1)],189,320,0,primeAtlas.drop 2⟩
private abbrev c189 := children 8 n189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch189_0 : childSlice12 (accepts 9) c189 0 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch189_12 : childSlice12 (accepts 9) c189 12 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch189_15 : childSlice12 (accepts 9) c189 15 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch189_17 : childSlice12 (accepts 9) c189 17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed189 : accepts 10 n189 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch189_0
  apply suffixOfSlice12 batch189_12
  apply suffixOfSlice12 batch189_15
  apply suffixOfSlice12 batch189_17
  exact suffixEnd12 (i := 23) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27_9 : childSlice12 (accepts 10) c27 9 1 := sliceOne12 (x := n189) (by decide +kernel) closed189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27_10 : childSlice12 (accepts 10) c27 10 5 := by decide +kernel
private def n297 : KernelNode12 := ⟨[(3,3),(11,1)],297,480,0,primeAtlas.drop 3⟩
private abbrev c297 := children 8 n297
private def n3861 : KernelNode12 := ⟨[(3,3),(11,1),(13,1)],3861,6720,0,primeAtlas.drop 4⟩
private abbrev c3861 := children 7 n3861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3861_0 : childSlice12 (accepts 8) c3861 0 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch3861_12 : childSlice12 (accepts 8) c3861 12 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed3861 : accepts 9 n3861 = true := by
  apply nodeOfSuffix12 (r := 7) (by decide +kernel)
  apply suffixOfSlice12 batch3861_0
  apply suffixOfSlice12 batch3861_12
  exact suffixEnd12 (i := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch297_0 : childSlice12 (accepts 9) c297 0 1 := sliceOne12 (x := n3861) (by decide +kernel) closed3861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch297_1 : childSlice12 (accepts 9) c297 1 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed297 : accepts 10 n297 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch297_0
  apply suffixOfSlice12 batch297_1
  exact suffixEnd12 (i := 14) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27_15 : childSlice12 (accepts 10) c27 15 1 := sliceOne12 (x := n297) (by decide +kernel) closed297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27_16 : childSlice12 (accepts 10) c27 16 3 := by decide +kernel
private def n351 : KernelNode12 := ⟨[(3,3),(13,1)],351,560,0,primeAtlas.drop 4⟩
private abbrev c351 := children 8 n351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch351_0 : childSlice12 (accepts 9) c351 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch351_7 : childSlice12 (accepts 9) c351 7 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed351 : accepts 10 n351 = true := by
  apply nodeOfSuffix12 (r := 8) (by decide +kernel)
  apply suffixOfSlice12 batch351_0
  apply suffixOfSlice12 batch351_7
  exact suffixEnd12 (i := 10) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27_19 : childSlice12 (accepts 10) c27 19 1 := sliceOne12 (x := n351) (by decide +kernel) closed351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch27_20 : childSlice12 (accepts 10) c27 20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed27 : accepts 11 n27 = true := by
  apply nodeOfSuffix12 (r := 9) (by decide +kernel)
  apply suffixOfSlice12 batch27_0
  apply suffixOfSlice12 batch27_9
  apply suffixOfSlice12 batch27_10
  apply suffixOfSlice12 batch27_15
  apply suffixOfSlice12 batch27_16
  apply suffixOfSlice12 batch27_19
  apply suffixOfSlice12 batch27_20
  exact suffixEnd12 (i := 28) (by decide +kernel)

theorem row3 : rootRow12 S A R 3 = true := closed27

private def n81 : KernelNode12 := ⟨[(3,4)],81,121,0,primeAtlas.drop 0⟩
private abbrev c81 := children 9 n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch81_0 : childSlice12 (accepts 10) c81 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch81_8 : childSlice12 (accepts 10) c81 8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch81_14 : childSlice12 (accepts 10) c81 14 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch81_18 : childSlice12 (accepts 10) c81 18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed81 : accepts 11 n81 = true := by
  apply nodeOfSuffix12 (r := 9) (by decide +kernel)
  apply suffixOfSlice12 batch81_0
  apply suffixOfSlice12 batch81_8
  apply suffixOfSlice12 batch81_14
  apply suffixOfSlice12 batch81_18
  exact suffixEnd12 (i := 25) (by decide +kernel)

theorem row4 : rootRow12 S A R 4 = true := closed81

private def n243 : KernelNode12 := ⟨[(3,5)],243,364,0,primeAtlas.drop 0⟩
private abbrev c243 := children 9 n243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch243_0 : childSlice12 (accepts 10) c243 0 13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem batch243_13 : childSlice12 (accepts 10) c243 13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed243 : accepts 11 n243 = true := by
  apply nodeOfSuffix12 (r := 9) (by decide +kernel)
  apply suffixOfSlice12 batch243_0
  apply suffixOfSlice12 batch243_13
  exact suffixEnd12 (i := 23) (by decide +kernel)

theorem row5 : rootRow12 S A R 5 = true := closed243

private def n729 : KernelNode12 := ⟨[(3,6)],729,1093,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed729 : accepts 11 n729 = true := by decide +kernel

theorem row6 : rootRow12 S A R 6 = true := closed729

private def n2187 : KernelNode12 := ⟨[(3,7)],2187,3280,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed2187 : accepts 11 n2187 = true := by decide +kernel

theorem row7 : rootRow12 S A R 7 = true := closed2187

private def n6561 : KernelNode12 := ⟨[(3,8)],6561,9841,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed6561 : accepts 11 n6561 = true := by decide +kernel

theorem row8 : rootRow12 S A R 8 = true := closed6561

private def n19683 : KernelNode12 := ⟨[(3,9)],19683,29524,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed19683 : accepts 11 n19683 = true := by decide +kernel

theorem row9 : rootRow12 S A R 9 = true := closed19683

private def n59049 : KernelNode12 := ⟨[(3,10)],59049,88573,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed59049 : accepts 11 n59049 = true := by decide +kernel

theorem row10 : rootRow12 S A R 10 = true := closed59049

private def n177147 : KernelNode12 := ⟨[(3,11)],177147,265720,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed177147 : accepts 11 n177147 = true := by decide +kernel

theorem row11 : rootRow12 S A R 11 = true := closed177147

private def n531441 : KernelNode12 := ⟨[(3,12)],531441,797161,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed531441 : accepts 11 n531441 = true := by decide +kernel

theorem row12 : rootRow12 S A R 12 = true := closed531441

private def n1594323 : KernelNode12 := ⟨[(3,13)],1594323,2391484,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed1594323 : accepts 11 n1594323 = true := by decide +kernel

theorem row13 : rootRow12 S A R 13 = true := closed1594323

private def n4782969 : KernelNode12 := ⟨[(3,14)],4782969,7174453,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed4782969 : accepts 11 n4782969 = true := by decide +kernel

theorem row14 : rootRow12 S A R 14 = true := closed4782969

private def n14348907 : KernelNode12 := ⟨[(3,15)],14348907,21523360,0,primeAtlas.drop 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem closed14348907 : accepts 11 n14348907 = true := by decide +kernel

theorem row15 : rootRow12 S A R 15 = true := closed14348907

theorem kernelRootTable12 : RootTable12 S A R := by
  intro e lo hi
  interval_cases e
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
end OMA.WeirdTwelve.KernelRootPrimitive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H3 := by
  exact OMA.WeirdTwelve.rootActual12 OMA.WeirdTwelve.fullParity12_prefix
    (OMA.WeirdTwelve.stepSoundOfLookups OMA.WeirdTwelve.initialSeed?_sound
      OMA.WeirdTwelve.lookupRepair_sound) OMA.WeirdTwelve.KernelRootPrimitive.kernelRootTable12
