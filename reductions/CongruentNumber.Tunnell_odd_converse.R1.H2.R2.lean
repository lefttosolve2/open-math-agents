import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic.Tauto
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity


/-!
# Tunnell's odd converse from 127 onward

Every positive squarefree congruent number admits coprime integers `0 < u < v`
with `uv(v-u)(v+u) = n k²`. The converse gives the triangle explicitly.
The parity of prime exponents determines the squareclass, and each odd prime
dividing n occurs in exactly one of the four factors.

For 127 ≤ n < 512, all 97 passing odd squarefree values have checked integer
certificates. The other 61 fail the representation-count equality. The open
hypothesis starts at 512 and requires a primitive slope whose quartic product
has the specified prime parities.

The parent reduction is due to @dogaozden. The symmetry-folded representation
counts come from @zzzfu411's proof of R1.H1, PR 93022. The candidate P,Q data
are from David Goldberg, “Triangle Sides for Congruent Numbers less than 10,000”
(https://arxiv.org/abs/2106.07373). Every row and finite exclusion is checked here.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R2

private def areaForm (u v : ℕ) := u * v * (v - u) * (v + u)
private def certificate (n : ℕ) : Prop :=
  ∃ u v k : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ 0 < k ∧ areaForm u v = n * k ^ 2

private theorem positive_triangle {n : ℕ} (hn : 0 < n) (hc : CongruentNumber.congruentNumber n) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ (n : ℚ) = a * b / 2 := by
  obtain ⟨x, y, z, he, ha⟩ := hc
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hxy : x*y = 2*n := by linarith
  have hp : 0 < x*y := by linarith
  have hx : x ≠ 0 := by intro h; simp [h] at hp
  have hy : y ≠ 0 := by intro h; simp [h] at hp
  refine ⟨|x|, |y|, |z|, abs_pos.mpr hx, abs_pos.mpr hy, abs_nonneg _, ?_, ?_⟩
  · simpa only [sq_abs] using he
  · rw [← abs_mul, abs_of_pos hp]
    linarith

private theorem rational_square {n : ℕ} (hn : 0 < n) (hc : CongruentNumber.congruentNumber n) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ IsSquare (n * areaForm u v) := by
  obtain ⟨a,b,c,ha,hb,hc0,he,harea⟩ := positive_triangle hn hc
  have hd : 0 < c+a := by linarith
  have hbc : b ≤ c := by nlinarith [sq_nonneg a, sq_nonneg (b-c)]
  let t := b/(c+a)
  have ht0 : 0 < t := div_pos hb hd
  have ht1 : t < 1 := (div_lt_one hd).mpr (by linarith)
  have hbt : b * (1-t^2) = 2*a*t := by
    dsimp [t]
    field_simp
    linear_combination -he
  have hcub : (n : ℚ) * t * (1-t^2) = (a*t)^2 := by
    rw [harea]
    linear_combination (a*t/2) * hbt
  let u := t.num.natAbs
  let v := t.den
  have hv : (0 : ℚ) < v := by exact_mod_cast t.den_pos
  have hnum : (u : ℚ) = t.num := by
    have h : (u : ℤ) = t.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr ht0).le
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) h
  have ht : (u : ℚ) / v = t := by rw [hnum]; exact t.num_div_den
  have huv : (u : ℚ) = t * v := (div_eq_iff hv.ne').mp ht
  have hu : 0 < u := by exact_mod_cast (show (0 : ℚ) < u by rw [huv]; positivity)
  have huvlt : u < v := by
    exact_mod_cast (show (u : ℚ) < v by rw [huv]; nlinarith [mul_pos (sub_pos.mpr ht1) hv])
  refine ⟨u,v,hu,huvlt,t.reduced,Rat.isSquare_natCast_iff.mp ?_⟩
  refine ⟨a*(u:ℚ)*v, ?_⟩
  simp only [areaForm,Nat.cast_mul,Nat.cast_sub huvlt.le,Nat.cast_add]
  rw [huv]
  linear_combination (v:ℚ)^4 * hcub

private theorem certify {n : ℕ} (hn : 0 < n) (hs : Squarefree n)
    (hc : CongruentNumber.congruentNumber n) : certificate n := by
  obtain ⟨u,v,hu,huv,hcop,w,hw⟩ := rational_square hn hc
  have hd : n ∣ w ^ 2 := by rw [pow_two,← hw]; exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd
  have hform : areaForm u v = n*k^2 := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * areaForm u v = w*w := hw
      _ = n*(n*k^2) := by rw [hk]; ring
  have hpos : 0 < areaForm u v := by
    unfold areaForm
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu (hu.trans huv)) (Nat.sub_pos_of_lt huv)) (by omega)
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [hform,this] at hpos
  exact ⟨u,v,k,hu,huv,hcop,hkpos,hform⟩

private theorem triangle_of_certificate {n : ℕ} (h : certificate n) : CongruentNumber.congruentNumber n := by
  obtain ⟨u,v,k,hu,huv,_,hk,he⟩ := h
  have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  let a := ((v:ℚ)^2-(u:ℚ)^2)/k
  let b := 2*(u:ℚ)*v/k
  let c := ((v:ℚ)^2+(u:ℚ)^2)/k
  refine ⟨a,b,c,?_,?_⟩
  · dsimp [a,b,c]; ring
  · have hcast := congrArg (Nat.cast : ℕ → ℚ) he
    simp only [areaForm,Nat.cast_mul,Nat.cast_sub huv.le,Nat.cast_add,Nat.cast_pow] at hcast
    dsimp [a,b]
    field_simp
    linear_combination -hcast

private theorem form_positive {u v : ℕ} (hu : 0 < u) (hv : u < v) : 0 < areaForm u v := by
  unfold areaForm
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu (hu.trans hv)) (Nat.sub_pos_of_lt hv)) (by omega)

private theorem parity_squareclass {n f : ℕ} (hs : Squarefree n) (hf : 0 < f) :
    (∃ k : ℕ, 0 < k ∧ f = n*k^2) ↔ ∀ p : ℕ, f.factorization p % 2 = n.factorization p := by
  constructor
  · rintro ⟨k,hk,rfl⟩ p
    rw [Nat.factorization_mul hs.ne_zero (pow_ne_zero _ hk.ne'),Nat.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    have := hs.natFactorization_le_one p
    omega
  · intro matchParity
    let k := Nat.floorRoot 2 f
    have hk : k ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hf.ne'⟩
    refine ⟨k,Nat.pos_of_ne_zero hk,Nat.eq_of_factorization_eq hf.ne' (Nat.mul_ne_zero hs.ne_zero (pow_ne_zero _ hk)) ?_⟩
    intro p
    rw [Nat.factorization_mul hs.ne_zero (pow_ne_zero _ hk),Nat.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,k,Nat.factorization_floorRoot,
      Finsupp.floorDiv_apply,Nat.floorDiv_eq_div]
    have := matchParity p
    omega

private theorem odd_prime_unique_factor {n u v k p : ℕ} (huv : u < v) (hcop : u.Coprime v)
    (he : areaForm u v = n*k^2) (hp : p.Prime) (hodd : 2 < p) (hd : p ∣ n) :
    ([u,v,v-u,v+u].filter (fun x => decide (p ∣ x))).length = 1 := by
  have hdiv : p ∣ areaForm u v := he ▸ dvd_mul_of_dvd_left hd _
  simp only [areaForm,hp.dvd_mul] at hdiv
  have disjoint {a b : ℕ} (h : a.Coprime b) (da : p ∣ a) (db : p ∣ b) : False := by
    have both := Nat.dvd_gcd da db
    rw [h.gcd_eq_one] at both
    exact hp.not_dvd_one both
  have huts : u.Coprime (v+u) := by simpa using hcop
  have hvts : v.Coprime (v+u) := by simpa using hcop.symm
  have hutd : u.Coprime (v-u) := (Nat.coprime_sub_self_right huv.le).mpr hcop
  have hvtd : v.Coprime (v-u) := (Nat.coprime_self_sub_right huv.le).mpr hcop.symm
  have htwo : ¬ p ∣ 2 := fun h => (not_le.mpr hodd) (Nat.le_of_dvd (by decide) h)
  have hlast (dm : p ∣ v-u) (ds : p ∣ v+u) : False := by
    have a : p ∣ 2*u := by
      have e : (v+u) - (v-u) = 2*u := by omega
      rw [← e]
      exact Nat.dvd_sub ds dm
    have b : p ∣ 2*v := by
      have e : (v-u) + (v+u) = 2*v := by omega
      rw [← e]
      exact dvd_add dm ds
    exact disjoint hcop ((hp.dvd_mul.mp a).resolve_left htwo) ((hp.dvd_mul.mp b).resolve_left htwo)
  by_cases a : p ∣ u
  · simpa [a] using (show (¬ p ∣ v) ∧ (¬ p ∣ v-u) ∧ (¬ p ∣ v+u) from
      ⟨disjoint hcop a, disjoint hutd a, disjoint huts a⟩)
  by_cases b : p ∣ v
  · simpa [a,b] using (show (¬ p ∣ v-u) ∧ (¬ p ∣ v+u) from ⟨disjoint hvtd b,disjoint hvts b⟩)
  by_cases d : p ∣ v-u
  · simpa [a,b,d] using (show ¬ p ∣ v+u from hlast d)
  have e : p ∣ v+u := by tauto
  simp [a,b,d,e]

private def parityHit (n u v : ℕ) : Prop :=
  ∀ p : ℕ, (areaForm u v).factorization p % 2 = n.factorization p

private theorem parity_criterion {n : ℕ} (hs : Squarefree n) :
    CongruentNumber.congruentNumber n ↔ ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ parityHit n u v := by
  constructor
  · intro hc
    obtain ⟨u,v,k,hu,hv,hcop,hk,he⟩ := certify (Nat.pos_of_ne_zero hs.ne_zero) hs hc
    exact ⟨u,v,hu,hv,hcop,(parity_squareclass hs (form_positive hu hv)).mp ⟨k,hk,he⟩⟩
  · rintro ⟨u,v,hu,hv,hcop,hp⟩
    obtain ⟨k,hk,he⟩ := (parity_squareclass hs (form_positive hu hv)).mpr hp
    exact triangle_of_certificate ⟨u,v,k,hu,hv,hcop,hk,he⟩

-- Symmetry-folded counting lemmas from @zzzfu411's proof of R1.H1.
private def wt (k : ℕ) : ℕ := if k = 0 then 1 else 2

private lemma sum_Icc_neg (M : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc (-(M : ℤ)) M, f x.natAbs = ∑ k ∈ Finset.range (M + 1), wt k * f k := by
  induction M with
  | zero => simp [wt]
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hmem1 : -((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]; push_cast; omega
    have hmem2 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hsplit, Finset.sum_insert hmem2, Finset.sum_insert hmem1, Finset.sum_range_succ, ih]
    have h1 : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := Int.natAbs_natCast (M + 1)
    have h2 : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by rw [Int.natAbs_neg]; exact h1
    rw [h1, h2]
    simp only [wt, Nat.succ_ne_zero, ↓reduceIte]
    ring

private lemma sum_range_eq_list (m : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range m, g k = ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

private def countForm (a b c X Y Z n : ℕ) : ℕ :=
  ((List.range (X + 1)).map fun x =>
    wt x * ((List.range (Y + 1)).map fun y =>
      wt y * ((List.range (Z + 1)).map fun z =>
        wt z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0)).sum).sum).sum

private lemma ncard_quad_eq_countForm (a b c X Y Z n : ℕ)
    (hX : n < a * (X + 1) ^ 2) (hY : n < b * (Y + 1) ^ 2) (hZ : n < c * (Z + 1) ^ 2) :
    ({p : ℤ × ℤ × ℤ | (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}).ncard =
      countForm a b c X Y Z n := by
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(X : ℤ)) X ×ˢ (Finset.Icc (-(Y : ℤ)) Y ×ˢ Finset.Icc (-(Z : ℤ)) Z)
  let F : Finset (ℤ × ℤ × ℤ) :=
    box.filter (fun p => (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2)
  have hSF : ({p : ℤ × ℤ × ℤ |
      (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}) =
      (F : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, box, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · intro heq
      have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
      have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
      have hX' : (n : ℤ) < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by exact_mod_cast hX
      have hY' : (n : ℤ) < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by exact_mod_cast hY
      have hZ' : (n : ℤ) < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by exact_mod_cast hZ
      have hx2 : (a : ℤ) * x ^ 2 < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hy2 : (b : ℤ) * y ^ 2 < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hz2 : (c : ℤ) * z ^ 2 < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hxsq : x ^ 2 < ((X : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hx2 ha0
      have hysq : y ^ 2 < ((Y : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hy2 hb0
      have hzsq : z ^ 2 < ((Z : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hz2 hc0
      have hx1 : -((X : ℤ) + 1) < x := by nlinarith
      have hx2' : x < (X : ℤ) + 1 := by nlinarith
      have hy1 : -((Y : ℤ) + 1) < y := by nlinarith
      have hy2' : y < (Y : ℤ) + 1 := by nlinarith
      have hz1 : -((Z : ℤ) + 1) < z := by nlinarith
      have hz2' : z < (Z : ℤ) + 1 := by nlinarith
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, heq⟩
    · exact fun h => h.2
  rw [hSF, Set.ncard_coe_finset]
  dsimp only [F, box]
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_product]
  have hcast : ∀ x y z : ℤ,
      ((n : ℤ) = (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2) ↔
      (n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2) := by
    intro x y z
    rw [← Int.natAbs_sq x, ← Int.natAbs_sq y, ← Int.natAbs_sq z]
    exact_mod_cast Iff.rfl
  simp_rw [hcast]
  have hz : ∀ x y : ℤ,
      ∑ z ∈ Finset.Icc (-(Z : ℤ)) Z,
        (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2 then (1 : ℕ) else 0) =
      ∑ z ∈ Finset.range (Z + 1),
        wt z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x y
    exact sum_Icc_neg Z (fun z => if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0)
  simp_rw [hz]
  have hy : ∀ x : ℤ,
      ∑ y ∈ Finset.Icc (-(Y : ℤ)) Y,
        ∑ z ∈ Finset.range (Z + 1),
          wt z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) =
      ∑ y ∈ Finset.range (Y + 1),
        wt y * ∑ z ∈ Finset.range (Z + 1),
          wt z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x
    exact sum_Icc_neg Y (fun y =>
      ∑ z ∈ Finset.range (Z + 1), wt z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))
  simp_rw [hy]
  rw [sum_Icc_neg X (fun x =>
    ∑ y ∈ Finset.range (Y + 1),
      wt y * ∑ z ∈ Finset.range (Z + 1),
        wt z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))]
  unfold countForm
  simp_rw [sum_range_eq_list]


-- David Goldberg's published P,Q data, converted to reduced quartic certificates.
-- https://github.com/dgpaloalto/Congruent-Numbers/blob/main/congruent10000.csv
private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (127, 305111826865145547009, 306317326339867638016, 736495378234043911137389188146160344240),
  (133, 143811, 256036, 3524621430),
  (137, 3136, 3425, 385560),
  (141, 1, 48, 28),
  (143, 1849, 101124, 115613670),
  (145, 20, 29, 42),
  (149, 56644, 93125, 439806150),
  (151, 35721, 115600, 574934220),
  (157, 166136231668185267540804, 443624018997429899709925, 8912332268928859588025535178967163570016480830),
  (159, 11449, 33124, 48003410),
  (161, 7, 16, 12),
  (165, 11, 16, 12),
  (167, 3447686089, 115222229136, 177629677291221514380),
  (173, 2367961190733987384484, 2404644000341688241925, 75909946247628040203029119534348866602010),
  (181, 1221502500, 3073858021, 406267215244957950),
  (183, 456300, 17853541, 3765688121910),
  (191, 384957657745092721, 404727588018561600, 3568623927917636168751328944250920),
  (197, 103880003159716, 1991322221917925, 64439689636898922846150369810),
  (199, 273684876201, 13933945152400, 1928529189133642599684180),
  (205, 4, 45, 42),
  (213, 724201, 7680000, 1235498139200),
  (215, 361, 3844, 307458),
  (219, 48, 121, 572),
  (221, 4, 13, 6),
  (223, 14384824876061849889, 50942322536708571136, 88587879525277484857293949338084103680),
  (229, 7574220900, 874407840421, 4702253228744890306590),
  (231, 4, 7, 2),
  (237, 104961675, 1888250116, 54520331074679470),
  (239, 14161, 14400, 2413320),
  (247, 34539129, 35976004, 22576901306850),
  (253, 91091, 125316, 578080230),
  (255, 1, 16, 4),
  (257, 10816, 23409, 20606040),
  (263, 2196589972531420851340521356470969, 2415046965407199886472444395015056, 142550893797972739664870582906490524117043564169034167276752220620),
  (265, 4, 49, 42),
  (269, 6841040196454710370084, 1973658180741549394113125, 13982673950377860498968065650199181321431885050),
  (271, 10384564009711761, 90565100276929600, 167601091385705298574183772189880),
  (277, 1065773764946955463053657843204, 14983858080745346212342049973925, 3588613798085225956662249052689188307868598553227187196991370),
  (285, 49, 76, 210),
  (287, 19017237409, 19017513216, 114974772226906800),
  (291, 48, 49, 28),
  (293, 14764613336211576651809284, 15705303325706301534145925, 4762766469632333108222965194257935385233387939290),
  (295, 226796, 937445, 24419041062),
  (299, 13, 36, 42),
  (301, 729, 2752, 216648),
  (303, 27689958409, 40822586116, 57936327098044950230),
  (309, 1915203, 11957764, 3213365093666),
  (311, 124670583817928357228041, 190727483528715254643600, 1262109537904193960277040838243219045928931980),
  (313, 144, 169, 780),
  (317, 283607850589557281956, 2761253095084587196325, 136516735468212899956071234725187846640170),
  (319, 2401, 2500, 95550),
  (323, 304, 529, 9660),
  (327, 6897607500, 6922040749, 222040165998701050),
  (335, 6911641, 7828804, 1477727832438),
  (341, 2475, 13924, 4355970),
  (349, 12934512900, 19385975941, 12239797354871161710),
  (353, 64, 289, 2040),
  (357, 4, 21, 10),
  (359, 3302771130607081, 3302812394010000, 2877876036516673806107510100),
  (365, 9001075876, 80957528885, 113680409667015647274),
  (367, 246962909981075733725521615532807811435729, 268375455300992413724915588959538171729183296, 114050407738853750631608359832082767518079376219308184101394219075413146509389678315160),
  (371, 28, 53, 90),
  (373, 268218643743370556175474368869395176964, 2528397723062320973179188676827215493925, 107201443494211808167889197254014986335960455692374907877614218208587188475990),
  (381, 146523, 158404, 469783678),
  (383, 303839168346289, 403654067228736, 4755388358410431438938331720),
  (389, 5237316101673450088070309764, 84049783723809350326254513125, 89235921745254663625385807508154422976630093703442620550),
  (391, 308025, 327184, 1771109340),
  (395, 1, 80, 36),
  (397, 4280901693156, 4720652373925, 448885308462630886011990),
  (399, 57, 64, 88),
  (407, 4661617356, 4662023125, 14213155577261550),
  (413, 2277480771, 4110604996, 515212657502230470),
  (415, 245580241, 881971204, 19352186914363134),
  (421, 36031587602493924, 452568163984303525, 2807668591598828253796324040531070),
  (429, 1, 12, 2),
  (431, 3177076466844721, 193276189912334400, 230666246899456898385600379831560),
  (437, 29545171, 79459396, 170965971497790),
  (439, 43044356506452921, 70989410337024400, 148933311009967655462210150305620),
  (445, 80, 89, 156),
  (447, 461433361, 503643364, 4602045455289590),
  (453, 1567254468675, 1708547008996, 52306122623333765343290),
  (455, 1, 64, 24),
  (457, 41616, 64009, 117417300),
  (461, 36304957961648911912322500, 50724269719704638882388101, 70801953196959852670513004193806092214468027319150),
  (463, 141856298295251409, 1162623700824087616, 21778878429399901324219004893325880),
  (465, 15, 16, 4),
  (469, 1212201, 1467568, 50948462316),
  (471, 11548332, 141394357, 262387961668170),
  (479, 522076801, 2145542400, 100635556900635120),
  (485, 6611966596, 19921511285, 9793417876619371722),
  (487, 409136538889385517944610009, 1019034345734453406615667216, 27307546831463640678313465107648230171496431196451620),
  (493, 9162402086916, 59747170703125, 62214203936751351631428750),
  (501, 17330569, 239341872, 686869216526108),
  (503, 15492409457317760025384676078081128557650708009, 15881569125140359780032984660061332598637667216, 2443829513120340251274345677048827870568240796715886972139708070880129996110449481686516660),
  (505, 20, 101, 198),
  (509, 28900, 86021, 179056410),
  (511, 4601025, 359178304, 645871846980360)]

private def validRow (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n,u,v,k) := r
  decide (0 < u ∧ u < v ∧ u.Coprime v ∧ 0 < k ∧ areaForm u v = n*k^2)

set_option maxRecDepth 8192 in
private theorem witnesses_valid : witnesses.all validRow = true := by decide +kernel

private theorem lookup {n : ℕ} (h : n ∈ witnesses.map Prod.fst) : certificate n := by
  obtain ⟨⟨m,u,v,k⟩,hmem,eqn⟩ := List.mem_map.mp h
  have good := List.all_eq_true.mp witnesses_valid (m,u,v,k) hmem
  change m = n at eqn
  subst n
  refine ⟨u,v,k,?_⟩
  exact of_decide_eq_true good

private def sieve (n : ℕ) : Bool := [3,5,7,11,13,17,19].all (fun p => decide (n % (p*p) ≠ 0))

private theorem sieve_passes {n : ℕ} (h : Squarefree n) : sieve n = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have large : 2 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    omega
  apply decide_eq_true
  intro hz
  have unit := h p (Nat.dvd_of_mod_eq_zero hz)
  rw [Nat.isUnit_iff] at unit
  omega

private def fails (n : ℕ) : Prop :=
  2 * countForm 2 1 32 15 22 3 n ≠ countForm 2 1 8 15 22 7 n

private instance (n : ℕ) : Decidable (fails n) := inferInstanceAs (Decidable (_ ≠ _))

private def excluded1 : List {n : ℕ // fails n} := [
  ⟨129, by decide +kernel⟩,
  ⟨131, by decide +kernel⟩,
  ⟨139, by decide +kernel⟩,
  ⟨155, by decide +kernel⟩,
  ⟨163, by decide +kernel⟩,
  ⟨177, by decide +kernel⟩]

private def excluded2 : List {n : ℕ // fails n} := [
  ⟨179, by decide +kernel⟩,
  ⟨185, by decide +kernel⟩,
  ⟨187, by decide +kernel⟩,
  ⟨193, by decide +kernel⟩,
  ⟨195, by decide +kernel⟩,
  ⟨201, by decide +kernel⟩]

private def excluded3 : List {n : ℕ // fails n} := [
  ⟨203, by decide +kernel⟩,
  ⟨209, by decide +kernel⟩,
  ⟨211, by decide +kernel⟩,
  ⟨217, by decide +kernel⟩,
  ⟨227, by decide +kernel⟩,
  ⟨233, by decide +kernel⟩]

private def excluded4 : List {n : ℕ // fails n} := [
  ⟨235, by decide +kernel⟩,
  ⟨241, by decide +kernel⟩,
  ⟨249, by decide +kernel⟩,
  ⟨251, by decide +kernel⟩,
  ⟨259, by decide +kernel⟩,
  ⟨267, by decide +kernel⟩]

private def excluded5 : List {n : ℕ // fails n} := [
  ⟨273, by decide +kernel⟩,
  ⟨281, by decide +kernel⟩,
  ⟨283, by decide +kernel⟩,
  ⟨305, by decide +kernel⟩,
  ⟨307, by decide +kernel⟩,
  ⟨321, by decide +kernel⟩]

private def excluded6 : List {n : ℕ // fails n} := [
  ⟨329, by decide +kernel⟩,
  ⟨331, by decide +kernel⟩,
  ⟨337, by decide +kernel⟩,
  ⟨339, by decide +kernel⟩,
  ⟨345, by decide +kernel⟩,
  ⟨347, by decide +kernel⟩]

private def excluded7 : List {n : ℕ // fails n} := [
  ⟨355, by decide +kernel⟩,
  ⟨377, by decide +kernel⟩,
  ⟨379, by decide +kernel⟩,
  ⟨385, by decide +kernel⟩,
  ⟨393, by decide +kernel⟩,
  ⟨401, by decide +kernel⟩]

private def excluded8 : List {n : ℕ // fails n} := [
  ⟨403, by decide +kernel⟩,
  ⟨409, by decide +kernel⟩,
  ⟨411, by decide +kernel⟩,
  ⟨417, by decide +kernel⟩,
  ⟨419, by decide +kernel⟩,
  ⟨427, by decide +kernel⟩]

private def excluded9 : List {n : ℕ // fails n} := [
  ⟨433, by decide +kernel⟩,
  ⟨435, by decide +kernel⟩,
  ⟨443, by decide +kernel⟩,
  ⟨449, by decide +kernel⟩,
  ⟨451, by decide +kernel⟩,
  ⟨467, by decide +kernel⟩]

private def excluded10 : List {n : ℕ // fails n} := [
  ⟨473, by decide +kernel⟩,
  ⟨481, by decide +kernel⟩,
  ⟨483, by decide +kernel⟩,
  ⟨489, by decide +kernel⟩,
  ⟨491, by decide +kernel⟩,
  ⟨497, by decide +kernel⟩]

private def excluded11 : List {n : ℕ // fails n} := [
  ⟨499, by decide +kernel⟩]

private def excluded : List {n : ℕ // fails n} :=
  excluded1 ++ excluded2 ++ excluded3 ++ excluded4 ++ excluded5 ++ excluded6 ++ excluded7 ++ excluded8 ++ excluded9 ++ excluded10 ++ excluded11

set_option maxRecDepth 8192 in
private theorem finite_classification :
    ∀ i : Fin 385, let n := i.val + 127
      n % 2 = 1 → sieve n = true →
      n ∈ witnesses.map Prod.fst ∨ n ∈ excluded.map Subtype.val := by
  decide +kernel

private theorem small_cases (n : ℕ) (lo : 127 ≤ n) (hi : n < 512) (hs : Squarefree n) (ho : Odd n)
    (hc : 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard) : certificate n := by
  have hA : (CongruentNumber.A n).ncard = countForm 2 1 32 15 22 3 n := by
    have h := ncard_quad_eq_countForm 2 1 32 15 22 3 n (by omega) (by omega) (by omega)
    convert h using 2
    ext ⟨x,y,z⟩
    simp only [CongruentNumber.A, Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]
  have hB : (CongruentNumber.B n).ncard = countForm 2 1 8 15 22 7 n := by
    have h := ncard_quad_eq_countForm 2 1 8 15 22 7 n (by omega) (by omega) (by omega)
    convert h using 2
    ext ⟨x,y,z⟩
    simp only [CongruentNumber.B, Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]
  rw [hA,hB] at hc
  let i : Fin 385 := ⟨n-127,by omega⟩
  have he : i.val+127=n := by dsimp [i]; omega
  have h := finite_classification i
  dsimp only at h
  rw [he] at h
  rcases h (Nat.odd_iff.mp ho) (sieve_passes hs) with good | bad
  · exact lookup good
  · obtain ⟨⟨m,hm⟩,_,same⟩ := List.mem_map.mp bad
    change m = n at same
    subst m
    exact (hm hc).elim


private theorem finite_parity (n u v : ℕ) :
    parityHit n u v ↔ ∀ p ∈ (areaForm u v).primeFactors ∪ n.primeFactors,
      (areaForm u v).factorization p % 2 = n.factorization p := by
  constructor
  · exact fun h p _ => h p
  · intro h p
    by_cases inside : p ∈ (areaForm u v).primeFactors ∪ n.primeFactors
    · exact h p inside
    · have outside := not_or.mp (fun x => inside (Finset.mem_union.mpr x))
      have left : (areaForm u v).factorization p = 0 := Finsupp.notMem_support_iff.mp outside.1
      have right : n.factorization p = 0 := Finsupp.notMem_support_iff.mp outside.2
      simp [left,right]

/-- Finite interval of the odd converse, in primitive integer quartic certificates. -/
def H1 : Prop := ∀ n : ℕ, 127 ≤ n → n < 512 → Squarefree n → Odd n →
    2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    ∃ u v k : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ 0 < k ∧
      u * v * (v-u) * (v+u) = n * k^2

/-- Remaining odd converse, as a search over two coprime integers and finitely many prime parities. -/
def H2 : Prop := ∀ n : ℕ, 512 ≤ n → Squarefree n → Odd n →
    2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧
      ∀ p ∈ (u * v * (v-u) * (v+u)).primeFactors ∪ n.primeFactors,
        (u * v * (v-u) * (v+u)).factorization p % 2 = n.factorization p

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H2 := by
  intro small large n lo hs ho hc
  by_cases bound : n < 512
  · exact triangle_of_certificate (small n lo bound hs ho hc)
  · obtain ⟨u,v,hu,hv,hcop,parities⟩ := large n (by omega) hs ho hc
    exact (parity_criterion hs).mpr ⟨u,v,hu,hv,hcop,(finite_parity n u v).mpr parities⟩

theorem H1_holds : H1 := small_cases

theorem equivalent : OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H2 ↔ H2 := by
  constructor
  · intro parent n bound hs ho hc
    obtain ⟨u,v,hu,hv,hcop,parities⟩ := (parity_criterion hs).mp (parent n (by omega) hs ho hc)
    exact ⟨u,v,hu,hv,hcop,(finite_parity n u v).mp parities⟩
  · exact main H1_holds

end OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R2
