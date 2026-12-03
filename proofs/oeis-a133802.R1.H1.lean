import OMAReductions.R_oeis_a133802_R1
import Mathlib.Tactic

-- Step oeis-a133802.R1.H1: hypothesis H1 of reduction oeis-a133802.R1
-- Credit: @ehsanmok

/-!
Finite check up to 10000. Cousin primes up to 10000 are encoded as a bit mask, verified against a
trial-division primality test proved equivalent to Nat.Prime. Each n is then checked by a kernel
search over all splittings n = p + (n - p).
-/

namespace OMA.P_oeis_a133802_R1_H1

open OMA.S_oeis_a133802

/-- Trial division: no divisor `m` with `d ≤ m < d + k` and `m * m ≤ p`. -/
def tdiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => decide (p < d * d) || (p % d != 0 && tdiv p k (d + 1))

theorem tdiv_iff (p : ℕ) : ∀ k d, tdiv p k d = true ↔
    ∀ m, d ≤ m → m < d + k → m * m ≤ p → ¬ m ∣ p := by
  intro k
  induction k with
  | zero => intro d; simp only [tdiv, true_iff]; intro m h1 h2; omega
  | succ k ih =>
    intro d
    simp only [tdiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm1 hm2 hm3
      · have : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
        omega
      · rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
        · exact fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
        · exact h2 m (by omega) (by omega) hm3
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun hmod => h d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod), ?_⟩
        intro m hm1 hm2 hm3
        exact h m (by omega) (by omega) hm3

/-- Boolean primality test by trial division. -/
def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p) && tdiv p p 2

theorem isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, tdiv_iff, Nat.le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmm => h m hm ?_ hmm⟩
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm _ hmm => h m hm hmm⟩

/-- Boolean cousin-prime test. -/
def cousinB (p : ℕ) : Bool :=
  isPrimeB p && (isPrimeB (p + 4) || (decide (4 < p) && isPrimeB (p - 4)))

theorem cousinB_iff (p : ℕ) : cousinB p = true ↔ IsCousinPrime p := by
  simp only [cousinB, IsCousinPrime, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    isPrimeB_iff]

/-- Bit mask of the cousin primes up to 10000 (bit p is set iff p is a cousin prime). -/
def M : ℕ := 2041249392551066835822189660211074190773507426725330622651368359934810509650578754321993247653579637745430202677593852626505485009732056268142652473156659808171267392947636273081490669390747273627032000762449248594625961554571185447897206882152043873679638650791203686240159315230764117551480173327755830101061617193076173067448029597139741542925317462499258909138674009425302615324491707368550954913282918525553093676133433045896125875043892301521032682832102715006445670269535625664947445694342449036980777061209723534784081336523310636029494836600366665773185772232209964905483759074810436545926553918134687357241068236483175308357959129367780714685087192835249937214676720200078647205956908029793050851721791079857447017748098986379529189451190494873310515926175198626303108082986467903650460027250746444092777424625376675063276392018736966429547418026258291056791469742909359589962861317994022992805465359664539016750272955154246101274249251129655830835355858400652665726583515187859799386360016111757446316939287235963929307953221834550859242892319451660712933025947246062432970301460514816428600624263789317334981723767682399661577244648157453907827268191632699386286520051906377579103203286517865088248256093557521301092551236788942962677912801505563517809246100039214422708619420218937504396071758808001217272043693034544488809475761046767439686736252243009728850852188799495909968469828773962510294370746978645984153324029634982870894250924032846854160466260627046786450058997378061731356228828090796018428555731015030506237918311500278337067270674711022578448810407987083725205087284055767389113207878588087786660926240706364540653938967837379557744961477146886099419765421966314802679395130984474075652789943965693640189288549012671494990503012114272913529654060792131931163156587382822038780172935382857875106334984710032504398727550912187466384624278324255829907785038700051119534376754469318522961665110037708187556485161300798383213513941580532731229311041899624855425015824328911286474502636229291915159572783112454316136356131177479740356175121645411727000824175080423635159536560134781149363450988224697018383771398620255597457858099191902612160587393912821829481787338591281562446456765418686296894268366024074712810318108154908738811413132493679725063974401644488685665677740971581301490283309195339530159991510952488594063480628470643086808334829561449297188554141476490672863115690330584122780872426825804669434560739699831816161899914935468572358356053737188703604644786166122040263230369817749350425076393260130288752551811494182587036197945105821103121401603857280295319313475195052854701803885267288685890400339544849971924255536897900180882606615384577662847390777982907064368990227555095369590040649057122004315576229988576272068360773839240837467303546652322396509164866317177154189539423726211833999643322424633387908167967623758094342114489600504071938399527180121796817686530844212087690928598008060482992054369935760344866300779072990789380232

/-- Fast cousin-prime lookup in the bit mask. -/
def cm (p : ℕ) : Bool := (M >>> p) % 2 == 1

def eqB : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => (cm lo == cousinB lo) && eqB (lo + 1) k

theorem eqB_spec : ∀ k lo, eqB lo k = true → ∀ p, lo ≤ p → p < lo + k → cm p = cousinB p := by
  intro k
  induction k with
  | zero => intro lo _ p h1 h2; omega
  | succ k ih =>
    intro lo h p h1 h2
    simp only [eqB, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 p (by omega) (by omega)

theorem e0 : eqB 0 2500 = true := by decide +kernel

theorem e1 : eqB 2500 2500 = true := by decide +kernel

theorem e2 : eqB 5000 2500 = true := by decide +kernel

theorem e3 : eqB 7500 2501 = true := by decide +kernel

theorem cm_eq (p : ℕ) (hp : p ≤ 10000) : cm p = cousinB p := by
  rcases Nat.lt_or_ge p 5000 with h | h
  · rcases Nat.lt_or_ge p 2500 with h' | h'
    · exact eqB_spec 2500 0 e0 p (Nat.zero_le _) (by omega)
    · exact eqB_spec 2500 2500 e1 p h' (by omega)
  · rcases Nat.lt_or_ge p 7500 with h' | h'
    · exact eqB_spec 2500 5000 e2 p h (by omega)
    · exact eqB_spec 2501 7500 e3 p h' (by omega)

/-- Search for a representation `n = p + (n - p)` with `d ≤ p < d + k`. -/
def repB (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => (cm d && cm (n - d)) || repB n k (d + 1)

theorem repB_iff (n : ℕ) : ∀ k d, repB n k d = true ↔
    ∃ p, d ≤ p ∧ p < d + k ∧ cm p = true ∧ cm (n - p) = true := by
  intro k
  induction k with
  | zero => intro d; simp only [repB, Bool.false_eq_true, false_iff, not_exists, not_and]; intro p h1 h2; omega
  | succ k ih =>
    intro d
    simp only [repB, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨p, hp1, hp2, h1, h2⟩)
      · exact ⟨d, le_rfl, by omega, h1, h2⟩
      · exact ⟨p, by omega, by omega, h1, h2⟩
    · rintro ⟨p, hp1, hp2, h1, h2⟩
      rcases Nat.eq_or_lt_of_le hp1 with rfl | hlt
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨p, by omega, by omega, h1, h2⟩

theorem hasRep_iff (n : ℕ) (hn : n ≤ 10000) : repB n (n + 1) 0 = true ↔
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  rw [repB_iff]
  constructor
  · rintro ⟨p, -, hp, h1, h2⟩
    rw [cm_eq p (by omega)] at h1
    rw [cm_eq (n - p) (by omega)] at h2
    exact ⟨p, n - p, (cousinB_iff p).mp h1, (cousinB_iff _).mp h2, by omega⟩
  · rintro ⟨p, q, h1, h2, rfl⟩
    refine ⟨p, Nat.zero_le _, by omega, ?_, ?_⟩
    · rw [cm_eq p (by omega)]
      exact (cousinB_iff p).mpr h1
    · rw [Nat.add_sub_cancel_left, cm_eq q (by omega)]
      exact (cousinB_iff q).mpr h2

/-- The listed values. -/
def L : List ℕ := [2, 4, 8, 12, 68, 72, 76, 278, 282, 286, 638, 642, 644, 648, 652, 908, 912, 916, 1058, 1062, 1066, 1328, 1332, 1336, 1418, 1422, 2114, 2118, 2122, 2294, 2298, 2302, 2528, 2532, 2536, 2948, 2952]

def memB (n : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => n == a || memB n l

theorem memB_iff (n : ℕ) : ∀ l, memB n l = true ↔ n ∈ l := by
  intro l
  induction l with
  | nil => simp [memB]
  | cons a l ih => simp [memB, ih]

/-- Check for one `n`. -/
def goodB (n : ℕ) : Bool :=
  (decide (0 < n) && n % 2 == 0 && !repB n (n + 1) 0) == memB n L

def allB : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => goodB lo && allB (lo + 1) k

theorem allB_spec : ∀ k lo, allB lo k = true → ∀ n, lo ≤ n → n < lo + k → goodB n = true := by
  intro k
  induction k with
  | zero => intro lo _ n h1 h2; omega
  | succ k ih =>
    intro lo h n h1 h2
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

theorem c0 : allB 0 2500 = true := by decide +kernel

theorem c1 : allB 2500 2500 = true := by decide +kernel

theorem c2 : allB 5000 2500 = true := by decide +kernel

theorem c3 : allB 7500 2501 = true := by decide +kernel

theorem all_good (n : ℕ) (hn : n ≤ 10000) : goodB n = true := by
  rcases Nat.lt_or_ge n 5000 with h | h
  · rcases Nat.lt_or_ge n 2500 with h' | h'
    · exact allB_spec 2500 0 c0 n (Nat.zero_le _) (by omega)
    · exact allB_spec 2500 2500 c1 n h' (by omega)
  · rcases Nat.lt_or_ge n 7500 with h' | h'
    · exact allB_spec 2500 5000 c2 n h (by omega)
    · exact allB_spec 2501 7500 c3 n h' (by omega)

end OMA.P_oeis_a133802_R1_H1

open OMA.P_oeis_a133802_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a133802_R1.H1 := by
  intro n hn
  have h := all_good n hn
  rw [← hasRep_iff n hn, Nat.even_iff]
  have hL : n ∈ ({2, 4, 8, 12, 68, 72, 76, 278, 282, 286, 638, 642, 644, 648, 652, 908, 912, 916, 1058, 1062, 1066, 1328, 1332, 1336, 1418, 1422, 2114, 2118, 2122, 2294, 2298, 2302, 2528, 2532, 2536, 2948, 2952} : Set ℕ) ↔ memB n L = true := by
    rw [memB_iff]
    simp only [L, List.mem_cons, Set.mem_insert_iff, Set.mem_singleton_iff, List.not_mem_nil,
      or_false]
  rw [hL]
  simp only [goodB, beq_iff_eq] at h
  rw [← h]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', Bool.not_eq_true,
    and_assoc]
