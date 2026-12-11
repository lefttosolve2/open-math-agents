import OMAReductions.R_oeis_a215199_R1

/-!
The modular inverse and the two residues are checked for each of the five
unordered exotic base pairs on every interval in the table.

Credit: @rongou
-/

namespace OMA.ConsecPowerWindows
open OMA.R_oeis_a215199_R1

private def partners : List (ℕ × ℕ) := [(2,5),(2,7),(3,5),(3,7),(5,7)]

/-- Newton's modular inverse iteration. The test independently checks the two residues. -/
private def inverseIter (b m : ℕ) : ℕ → ℕ → ℕ
  | 0,v => v
  | t+1,v =>
    let w := inverseIter b m t v
    w*(m+2-(b*w%m))%m

private def residues (q s L : ℕ) : ℕ × ℕ :=
  let A := q^L
  let B := s^L
  let v := inverseIter (B%A) A (L.log2+1) ((B%q)^(q-2)%q)
  let w := B*v
  (w-1,A*B-w)

private def clear (A B bound z : ℕ) : Bool :=
  decide (A ∣ z ∧ B ∣ z+1 ∧ z < A*B ∧ bound ≤ z)

private def clearPair (q s L bound : ℕ) : Bool :=
  let (u,v) := residues q s L
  clear (q^L) (s^L) bound u && clear (s^L) (q^L) bound v

private def window (L U : ℕ) : Bool :=
  partners.all fun p => clearPair p.1 p.2 L (9^U)

private theorem ordered {q s : ℕ} (hq : q ∈ ([2,3,5,7] : List ℕ))
    (hs : s ∈ ([2,3,5,7] : List ℕ)) (hne : q ≠ s) (hqs : 10 ≤ q*s) :
    (q,s) ∈ partners ∨ (s,q) ∈ partners := by
  simp at hq hs
  rcases hq with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl <;> norm_num [partners] at *

private theorem clear_sound {q s L n bound z x : ℕ} (hco : q.Coprime s)
    (h : clear (q^L) (s^L) bound z = true) (hl : L ≤ n) (hx : x+1 ≤ bound)
    (h1 : q^n ∣ x) (h2 : s^n ∣ x+1) : False := by
  obtain ⟨hz,hz',hM,hB⟩ := of_decide_eq_true h
  rw [← mul_pow] at hM
  have he := (pair_congr hco ((pow_dvd_pow q hl).trans h1) ((pow_dvd_pow s hl).trans h2) hz hz').eq_of_lt_of_lt
    (by omega) hM
  omega

theorem clear_window {L U n q s x : ℕ} (hw : window L U = true) (hl : L ≤ n) (hu : n ≤ U)
    (hq : q ∈ ([2,3,5,7] : List ℕ)) (hs : s ∈ ([2,3,5,7] : List ℕ))
    (hne : q ≠ s) (hqs : 10 ≤ q*s) (hx : x+1 ≤ 9^n)
    (h1 : q^n ∣ x) (h2 : s^n ∣ x+1) : False := by
  have hb := hx.trans (Nat.pow_le_pow_right (by decide : 0 < 9) hu)
  have coeff : ∀ p ∈ partners, p.1.Coprime p.2 := by decide
  rcases ordered hq hs hne hqs with hor|hor
  · have test := List.all_eq_true.mp hw (q,s) hor
    obtain ⟨cert,_⟩ := Bool.and_eq_true_iff.mp test
    exact clear_sound (coeff _ hor) cert hl hb h1 h2
  · have test := List.all_eq_true.mp hw (s,q) hor
    obtain ⟨_,cert⟩ := Bool.and_eq_true_iff.mp test
    exact clear_sound (coeff _ hor).symm cert hl hb h1 h2

private def cover (lo hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (hi<lo)
  | (l,u)::rest => decide (l≤lo ∧ lo≤u) && cover (u+1) hi rest

private theorem interval_mem {lo hi n : ℕ} {rows : List (ℕ × ℕ)}
    (hc : cover lo hi rows = true) (hl : lo ≤ n) (hu : n ≤ hi) :
    ∃ p ∈ rows, p.1 ≤ n ∧ n ≤ p.2 := by
  induction rows generalizing lo with
  | nil => have := of_decide_eq_true hc; omega
  | cons row rest ih =>
    obtain ⟨l,u⟩ := row
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : l ≤ lo ∧ lo ≤ u := of_decide_eq_true step
    by_cases h : n ≤ u
    · exact ⟨(l,u),by simp,hh.1.trans hl,h⟩
    · obtain ⟨p,hp,hp'⟩ := ih tail (by omega)
      exact ⟨p,List.mem_cons_of_mem _ hp,hp'⟩


private def checkedWindows : List (ℕ × ℕ) := [
    (55,56), (57,58), (59,61), (62,64), (65,67), (68,70), (71,73),
    (74,76), (77,79), (80,83), (84,87), (88,91), (92,95), (96,98),
    (99,102), (103,107), (108,112), (113,116), (117,122), (123,128), (129,134),
    (135,140), (141,147), (148,153), (154,161), (162,169), (170,176), (177,184),
    (185,193), (194,202), (203,212), (213,222), (223,232), (233,243), (244,254),
    (255,265), (266,278), (279,291), (292,305), (306,320), (321,335), (336,351),
    (352,368), (369,386), (387,404), (405,424), (425,444), (445,463), (464,485),
    (486,508), (509,532), (533,557), (558,584), (585,611), (612,640), (641,671),
    (672,703), (704,736), (737,771), (772,808), (809,847), (848,888), (889,930),
    (931,975), (976,1021), (1022,1070), (1071,1121), (1122,1175), (1176,1231), (1232,1290),
    (1291,1352), (1353,1416), (1417,1484), (1485,1555), (1556,1629), (1630,1707), (1708,1788),
    (1789,1874), (1875,1964), (1965,2058), (2059,2157), (2158,2261), (2262,2369), (2370,2482),
    (2483,2601), (2602,2726), (2727,2857), (2858,2994), (2995,3137), (3138,3288), (3289,3445),
    (3446,3610), (3611,3783), (3784,3964), (3965,4154), (4155,4353), (4354,4562), (4563,4781),
    (4782,5010), (5011,5250), (5251,5502), (5503,5766), (5767,6043), (6044,6332), (6333,6636),
    (6637,6954), (6955,7287), (7288,7637), (7638,8003), (8004,8387), (8388,8788), (8789,9209),
    (9210,9650), (9651,10113), (10114,10597), (10598,11105), (11106,11637), (11638,12194), (12195,12779),
    (12780,13392), (13393,14034), (14035,14707), (14708,15412), (15413,16150), (16151,16925), (16926,17737),
    (17738,18587), (18588,19478), (19479,20410), (20411,21389), (21390,22414), (22415,23489), (23490,24616),
    (24617,25796), (25797,27033), (27034,28328), (28329,29686), (29687,31110), (31111,32602), (32603,34166),
    (34167,35804), (35805,37521), (37522,39319), (39320,41204), (41205,43178), (43179,45249), (45250,47419),
    (47420,49693), (49694,52076), (52077,54573), (54574,57190), (57191,59932), (59933,62806), (62807,65818),
    (65819,68974), (68975,72282), (72283,75748), (75749,79380), (79381,83187), (83188,87176), (87177,91356),
    (91357,95737), (95738,100328), (100329,105139), (105140,110180), (110181,115462), (115463,120999), (121000,126801),
    (126802,132881), (132882,139253), (139254,145930), (145931,152927), (152928,160260), (160261,167944), (167945,175997),
    (175998,184436), (184437,193280), (193281,202548), (202549,212260), (212261,222438), (222439,233104), (233105,244282),
    (244283,255996), (255997,268271), (268272,281135), (281136,294616), (294617,308743), (308744,323548), (323549,339062),
    (339063,355321), (355322,372359), (372360,390214), (390215,408925), (408926,428534), (428535,449083), (449084,470617),
    (470618,493183), (493184,516832), (516833,541615), (541616,567585), (567586,594802), (594803,623323), (623324,653212),
    (653213,684534), (684535,717358), (717359,751757), (751758,787805), (787806,825581), (825582,865169), (865170,906655),
    (906656,950131), (950132,995691), (995692,1000000)]

private theorem windows_pass : checkedWindows.all (fun p => window p.1 p.2) = true := by
  decide +kernel

/-- No nonstandard ordered pair of prime bases can even divide the two endpoints
    at the given powers anywhere in the certified interval below 9^n. -/
theorem exclusion {n q s x : ℕ} (hl : 55 ≤ n) (hu : n ≤ 1000000)
    (hq : q ∈ ([2,3,5,7] : List ℕ)) (hs : s ∈ ([2,3,5,7] : List ℕ))
    (hne : q ≠ s) (hqs : 10 ≤ q*s) (hx : x+1 ≤ 9^n) (h1 : q^n ∣ x) (h2 : s^n ∣ x+1) : False := by
  have coverage : cover 55 1000000 checkedWindows = true := by decide +kernel
  obtain ⟨p,hp,ha,hb⟩ := interval_mem coverage hl hu
  exact clear_window (List.all_eq_true.mp windows_pass p hp) ha hb hq hs hne hqs hx h1 h2

end OMA.ConsecPowerWindows

theorem OMA.solution : OMA.R_oeis_a215199_R1.H2 := by
  intro n hl hu q hq s hs hne hqs x hx hq' hs'
  exact OMA.ConsecPowerWindows.exclusion hl hu hq hs hne hqs hx hq' hs'
