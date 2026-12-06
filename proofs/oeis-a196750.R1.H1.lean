import OMAReductions.R_oeis_a196750_R1

/-! Exact small classification and unconditional structural results. Every odd term forces both even neighbors. Among any 64 consecutive ternary exponents, at least 11 entire bands have no qualifying halves. The analogous minimum is at least one in every 13 exponents. -/

namespace OMA.A196750Small
namespace SwingSmall
abbrev bases : List ℕ := [3,5,7,11]
def good (n : ℕ) : Prop := ∀ p ∈ bases, ∀ e : ℕ, 2*(n%p^e) < p^e

def base (c : ℕ) : ℕ :=
  match c%4 with
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | _ => 11

theorem base_mem (c : ℕ) : base c ∈ bases := by
  unfold base
  split <;> decide

def jump (c x : ℕ) : ℕ :=
  let P := (base c)^(c/4)
  if P ≤ 2*(x%P) then (x/P+1)*P else x

theorem jump_le {n x : ℕ} (h : good n) (hx : x ≤ n) (c : ℕ) : jump c x ≤ n := by
  let P := (base c)^(c/4)
  have test : 2*(n%P) < P := h _ (base_mem c) (c/4)
  change (if P ≤ 2*(x%P) then (x/P+1)*P else x) ≤ n
  split
  next bad =>
    by_contra! missed
    have d := (Nat.div_lt_iff_lt_mul (by omega : 0<P)).mpr missed
    have l : x/P ≤ n/P := Nat.div_le_div_right hx
    have eq : n/P=x/P := by omega
    have xsplit := Nat.mod_add_div x P
    have nsplit := Nat.mod_add_div n P
    rw [eq] at nsplit
    omega
  next => exact hx

def walk : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, data, x => walk k (data/1024) (jump (data%1024) x)

theorem walk_le (k data x n : ℕ) (h : good n) (hx : x ≤ n) : walk k data x ≤ n := by
  induction k generalizing data x with
  | zero => exact hx
  | succ k ih => exact ih _ _ (jump_le h hx _)

def fit (n : ℕ) : Bool :=
  bases.all fun p => (List.range 8).all fun e => 2*(n%p^e) < p^e

theorem good_of_fit (n : ℕ) (lo : n ≤ 3160) (hc : fit n = true) : good n := by
  intro p hp e
  have min : 3 ≤ p := by simp [bases] at hp; omega
  by_cases early : e < 8
  · unfold fit at hc
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc p hp) e (List.mem_range.mpr early))
  · have big : 3^8 ≤ p^e := (Nat.pow_le_pow_left min _).trans
      (Nat.pow_le_pow_right (by omega : 0 < p) (by omega))
    have bound : 2*n < p^e := by norm_num1 at big;omega
    rwa [Nat.mod_eq_of_lt (by omega : n < p^e)]

set_option maxRecDepth 4096 in
private theorem low (n : ℕ) (hg : good n) (hn : 2 ≤ n) : 3160 ≤ n :=
  (show 3160 ≤ walk 18 0x14100541203c140440e0500d0400a0300601c0801404 2 by decide +kernel).trans
    (walk_le _ _ _ n hg hn)

set_option maxRecDepth 4096 in
private theorem high (n : ℕ) (hg : good n) (hn : 3161 ≤ n) : 3^128 ≤ n :=
  (show 3^128 ≤ walk 534 0x801227f0eb7e11e555f45551a53512525dc505d04e5c836d45439e84594d7b0df505d4429d0515125250e79116535e4449e05050a4e4fa7510e36d3934d35409c434ddc515cc418d7750db741414293d419d04f506730d340939720d3409353f9c03f9bc4b5b44a4cb6d12d6c121690cb6d1293d8c76911d30cf24859c30da431da0465942fcea670f26a121690ee681112ecea2fd9c2fd982ed902dd09379882dd88445942ed904458c379842dd8837984424da2ccda4157c404ab3e4d23f578404ab3497429cf5328a7338fd2ad5c27cc2550be27d583b4a33296c3e4ce5a0a7590ca570f128d5c3b5583a4be384ba5209b540be27cc226d48385482f8e5540e526cdd2d9443753c24d342e8e12e944375402d8d924d38354ae4d08f4c0aa3348b315202992c2a9283150c1fd1c28887324a621cc5278b9440bd20d18288c120d102e47f278bd1fd042d5102e50c2d4772490425908259042c500248773f0733d0a93e0a93d06f2189d2086b264d819cec228a51bc9d1d8c818c763407e1ace4284ec284e81ac9d1ac9916c813005b3205f33076330673809919cdc19cd82447a350633405f1d8cc2245f1c8c41b8851b8b81f4531d44f1887915cb8204b4198792c0662e07d2d0792a05e1b45a12ca419853188ac188a813c711786d2806d168472505611c9810c881386114890158652405210c591385511878144462204e154840fc59200550ec7c0ec780dc511d037134680f86c0f8680e8600e4500ac3d0d85c104640e85c0ac540c4440a83108c2d0a8350c8581042f104360ac540e42e09c2a0b4440d4580ac3215039140270d4230a83112031110260e01b0c01e0d01f0b4260d0170841e07c29088380783009434078300841a0b01a0a01604c0d038150600b028090180401c0c0340f09013044120800e02c0d01c0a 3161 by decide +kernel).trans
    (walk_le _ _ _ n hg hn)

theorem initial : OMA.R_oeis_a196750_R1.H1 := by
  intro n bound
  change good n ↔ _
  constructor
  · intro hg
    by_cases h : n < 2
    · omega
    have b := low n hg (by omega)
    by_cases eq : n=3160
    · exact Or.inr (Or.inr eq)
    · exact ((not_le_of_gt bound) (high n hg (by omega))).elim
  · rintro (rfl|rfl|rfl) <;> exact good_of_fit _ (by decide) (by decide)
end SwingSmall

namespace SwingRuns
open OMA.R_oeis_a196750_R1 OMA.S_oeis_a196750
def term (k : ℕ) : Prop := ∀ p ∈ ([3,5,7,11] : List ℕ), ¬p ∣ swing k

theorem no_three_halves (n : ℕ) : ¬(term (2*n) ∧ term (2*(n+1)) ∧ term (2*(n+2))) := by
  rintro ⟨a,b,c⟩
  have x := (even_four n).mp a 3 (by decide) 1
  have y := (even_four (n+1)).mp b 3 (by decide) 1
  have z := (even_four (n+2)).mp c 3 (by decide) 1
  norm_num1 at x y z
  omega

/-- Odd terms belong to triples with their even neighbors. No run contains
four successive terms, so the sequence consists of isolated even terms and
runs of exactly three terms. -/
theorem no_four_terms (k : ℕ) : ¬(term k ∧ term (k+1) ∧ term (k+2) ∧ term (k+3)) := by
  rintro ⟨a,b,c,d⟩
  let n := k/2
  rcases (show k=2*n ∨ k=2*n+1 by dsimp [n];omega) with e|e
  · have one : term (2*n) := e ▸ a
    have two : term (2*(n+1)) := by simpa only [show k+2=2*(n+1) by omega] using c
    have three := (odd_four (n+1)).mp (by simpa only [term, show k+3=2*(n+1)+1 by omega] using d)
    exact no_three_halves n ⟨one,two,three.2⟩
  · have one := (odd_four n).mp (e ▸ a)
    have three : term (2*(n+2)) := by simpa only [show k+3=2*(n+2) by omega] using d
    exact no_three_halves n ⟨one.1,one.2,three⟩

end SwingRuns

namespace SwingStrips
open OMA.A196750Arithmetic

def scaled (t q j : ℕ) : Prop := ∃ k : ℕ, 5^k*q ≤ 2*3^j*t ∧ 3^(j+1)*t ≤ 2*5^k*q

def supported (t q J K : ℕ) : Prop := ∃ S : Finset ℕ, K ≤ S.card ∧
  ∀ j ∈ S, j < J ∧ scaled t q j

def rowOK (L R : ℕ × ℕ) (W : List (ℕ × ℕ)) (J K : ℕ) : Bool :=
  decide (K ≤ (W.map Prod.fst).toFinset.card) && W.all fun w =>
    decide (w.1 < J ∧ 5^w.2*L.2 ≤ 2*3^w.1*L.1 ∧
      3^(w.1+1)*R.1 ≤ 2*5^w.2*R.2)

theorem lower {a b c d q t : ℕ} (p : 0<b) (h : a*b ≤ c*d) (g : d*q ≤ b*t) :
    a*q ≤ c*t := by
  refine Nat.le_of_mul_le_mul_right ?_ p
  calc
    _ = (a*b)*q := by ring
    _ ≤ (c*d)*q := Nat.mul_le_mul_right q h
    _ = c*(d*q) := by ring
    _ ≤ c*(b*t) := Nat.mul_le_mul_left c g
    _ = _ := by ring

theorem upper {a b c d q t : ℕ} (p : 0<b) (h : a*d ≤ c*b) (g : b*t ≤ d*q) :
    a*t ≤ c*q := by
  refine Nat.le_of_mul_le_mul_right ?_ p
  calc
    _ = a*(b*t) := by ring
    _ ≤ a*(d*q) := Nat.mul_le_mul_left a g
    _ = (a*d)*q := by ring
    _ ≤ (c*b)*q := Nat.mul_le_mul_right q h
    _ = _ := by ring

theorem from_row {t q J K : ℕ} (L R : ℕ × ℕ) (W : List (ℕ × ℕ))
    (lp : 0<L.2) (rp : 0<R.2) (lo : L.1*q ≤ L.2*t) (hi : R.2*t ≤ R.1*q)
    (ok : rowOK L R W J K = true) : supported t q J K := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨(W.map Prod.fst).toFinset,ok.1,?_⟩
  intro j hj
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  obtain ⟨range,a,b⟩ := ok.2 w mem
  exact ⟨range,w.2,lower lp a lo,upper rp b hi⟩

def blocked (s j : ℕ) : Prop := ∀ n : ℕ, 3^(s+j) ≤ n → n < 3^(s+j+1) →
    3 ∣ n.centralBinom ∨ 5 ∣ n.centralBinom

theorem strip_blocks {s j a : ℕ} (h : scaled (3^s) (5^a) j) : blocked s j := by
  obtain ⟨k,l,u⟩ := h
  have lo : 5^(k+a) ≤ 2*3^(s+j) := by simpa [pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using l
  have hi : 3^(s+j+1) ≤ 2*5^(k+a) := by simpa [pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using u
  intro n low high
  by_contra! both
  have nc3 := (carries 3 n (by decide)).mp both.1 (s+j+1)
  rw [Nat.mod_eq_of_lt high] at nc3
  have upperN : n < 5^(k+a) := by omega
  have nc5 := (carries 5 n (by decide)).mp both.2 (k+a)
  rw [Nat.mod_eq_of_lt upperN] at nc5
  omega

theorem in_scales {J K : ℕ} (result : ∀ t q : ℕ, q ≤ t → t ≤ 5*q → supported t q J K) (s : ℕ) :
    ∃ S : Finset ℕ, K ≤ S.card ∧ ∀ j ∈ S, j < J ∧ blocked s j := by
  let t := 3^s
  let a := Nat.log 5 t
  have pos : 0 < t := pow_pos (by decide) _
  obtain ⟨S,count,mem⟩ := result t (5^a) (Nat.pow_log_le_self _ pos.ne')
    (by simpa [Nat.pow_succ,Nat.mul_comm,a] using (Nat.lt_pow_succ_log_self (by decide : 1<5) t).le)
  exact ⟨S,count,fun j hj => ⟨(mem j hj).1,strip_blocks (mem j hj).2⟩⟩

end SwingStrips

namespace SwingStripData
open SwingStrips

private theorem partial13 (t q : ℕ) (left : q ≤ t) (right : t ≤ 5*q) : supported t q 13 1 := by
  by_cases h0 : 9*t ≤ 10*q
  · exact from_row (1,1) (10,9) [(1,1)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h1 : 531441*t ≤ 781250*q
  · exact from_row (10,9) (781250,531441) [(11,8)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h2 : 27*t ≤ 50*q
  · exact from_row (781250,531441) (50,27) [(2,2)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h3 : 1594323*t ≤ 3906250*q
  · exact from_row (50,27) (3906250,1594323) [(12,9)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h4 : 81*t ≤ 250*q
  · exact from_row (3906250,1594323) (250,81) [(3,3)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h5 : 3*t ≤ 10*q
  · exact from_row (250,81) (10,3) [(0,1)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h6 : 177147*t ≤ 781250*q
  · exact from_row (10,3) (781250,177147) [(10,8)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  exact from_row (781250,177147) (5,1) [(1,2)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)

theorem empty_in_13 (s : ℕ) : ∃ S : Finset ℕ, 1 ≤ S.card ∧
    ∀ j ∈ S, j < 13 ∧ blocked s j := in_scales partial13 s

private theorem partial64 (t q : ℕ) (left : q ≤ t) (right : t ≤ 5*q) : supported t q 64 11 := by
  by_cases h0 : 243*t ≤ 250*q
  · exact from_row (1,1) (250,243) [(1,1),(4,3),(17,12),(20,14),(23,16),(36,25),(39,27),(42,29),(45,31),(58,40),(61,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h1 : 8862938119652501095929*t ≤ 9313225746154785156250*q
  · exact from_row (250,243) (9313225746154785156250,8862938119652501095929) [(1,1),(14,10),(17,12),(20,14),(23,16),(36,25),(39,27),(42,29),(45,31),(58,40),(61,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h2 : 282429536481*t ≤ 305175781250*q
  · exact from_row (9313225746154785156250,8862938119652501095929) (305175781250,282429536481) [(1,1),(14,10),(17,12),(20,14),(23,16),(36,25),(39,27),(42,29),(55,38),(58,40),(61,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h3 : 9*t ≤ 10*q
  · exact from_row (305175781250,282429536481) (10,9) [(1,1),(14,10),(17,12),(20,14),(33,23),(36,25),(39,27),(42,29),(55,38),(58,40),(61,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h4 : 328256967394537077627*t ≤ 372529029846191406250*q
  · exact from_row (10,9) (372529029846191406250,328256967394537077627) [(11,8),(14,10),(17,12),(20,14),(33,23),(36,25),(39,27),(42,29),(55,38),(58,40),(61,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h5 : 10460353203*t ≤ 12207031250*q
  · exact from_row (372529029846191406250,328256967394537077627) (12207031250,10460353203) [(11,8),(14,10),(17,12),(20,14),(33,23),(36,25),(39,27),(52,36),(55,38),(58,40),(61,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h6 : 381520424476945831628649898809*t ≤ 454747350886464118957519531250*q
  · exact from_row (12207031250,10460353203) (454747350886464118957519531250,381520424476945831628649898809) [(11,8),(14,10),(17,12),(30,21),(33,23),(36,25),(39,27),(52,36),(55,38),(58,40),(61,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h7 : 12157665459056928801*t ≤ 14901161193847656250*q
  · exact from_row (454747350886464118957519531250,381520424476945831628649898809) (14901161193847656250,12157665459056928801) [(8,6),(11,8),(14,10),(17,12),(30,21),(33,23),(36,25),(39,27),(52,36),(55,38),(58,40)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h8 : 387420489*t ≤ 488281250*q
  · exact from_row (14901161193847656250,12157665459056928801) (488281250,387420489) [(8,6),(11,8),(14,10),(17,12),(30,21),(33,23),(36,25),(49,34),(52,36),(55,38),(58,40)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h9 : 14130386091738734504764811067*t ≤ 18189894035458564758300781250*q
  · exact from_row (488281250,387420489) (18189894035458564758300781250,14130386091738734504764811067) [(8,6),(11,8),(14,10),(27,19),(30,21),(33,23),(36,25),(49,34),(52,36),(55,38),(58,40)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h10 : 450283905890997363*t ≤ 596046447753906250*q
  · exact from_row (18189894035458564758300781250,14130386091738734504764811067) (596046447753906250,450283905890997363) [(5,4),(8,6),(11,8),(14,10),(27,19),(30,21),(33,23),(36,25),(49,34),(52,36),(55,38)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h11 : 14348907*t ≤ 19531250*q
  · exact from_row (596046447753906250,450283905890997363) (19531250,14348907) [(5,4),(8,6),(11,8),(14,10),(27,19),(30,21),(33,23),(46,32),(49,34),(52,36),(55,38)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h12 : 523347633027360537213511521*t ≤ 727595761418342590332031250*q
  · exact from_row (19531250,14348907) (727595761418342590332031250,523347633027360537213511521) [(5,4),(8,6),(11,8),(24,17),(27,19),(30,21),(33,23),(46,32),(49,34),(52,36),(55,38)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h13 : 16677181699666569*t ≤ 23841857910156250*q
  · exact from_row (727595761418342590332031250,523347633027360537213511521) (23841857910156250,16677181699666569) [(2,2),(5,4),(8,6),(11,8),(24,17),(27,19),(30,21),(33,23),(46,32),(49,34),(52,36)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h14 : 531441*t ≤ 781250*q
  · exact from_row (23841857910156250,16677181699666569) (781250,531441) [(2,2),(5,4),(8,6),(11,8),(24,17),(27,19),(30,21),(43,30),(46,32),(49,34),(52,36)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h15 : 19383245667680019896796723*t ≤ 29103830456733703613281250*q
  · exact from_row (781250,531441) (29103830456733703613281250,19383245667680019896796723) [(2,2),(5,4),(8,6),(21,15),(24,17),(27,19),(30,21),(43,30),(46,32),(49,34),(52,36)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h16 : 617673396283947*t ≤ 953674316406250*q
  · exact from_row (29103830456733703613281250,19383245667680019896796723) (953674316406250,617673396283947) [(2,2),(5,4),(8,6),(21,15),(24,17),(27,19),(30,21),(43,30),(46,32),(49,34),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h17 : 19683*t ≤ 31250*q
  · exact from_row (953674316406250,617673396283947) (31250,19683) [(2,2),(5,4),(8,6),(21,15),(24,17),(27,19),(40,28),(43,30),(46,32),(49,34),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h18 : 717897987691852588770249*t ≤ 1164153218269348144531250*q
  · exact from_row (31250,19683) (1164153218269348144531250,717897987691852588770249) [(2,2),(5,4),(18,13),(21,15),(24,17),(27,19),(40,28),(43,30),(46,32),(49,34),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h19 : 22876792454961*t ≤ 38146972656250*q
  · exact from_row (1164153218269348144531250,717897987691852588770249) (38146972656250,22876792454961) [(2,2),(5,4),(18,13),(21,15),(24,17),(27,19),(40,28),(43,30),(46,32),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h20 : 729*t ≤ 1250*q
  · exact from_row (38146972656250,22876792454961) (1250,729) [(2,2),(5,4),(18,13),(21,15),(24,17),(37,26),(40,28),(43,30),(46,32),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h21 : 26588814358957503287787*t ≤ 46566128730773925781250*q
  · exact from_row (1250,729) (46566128730773925781250,26588814358957503287787) [(2,2),(15,11),(18,13),(21,15),(24,17),(37,26),(40,28),(43,30),(46,32),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h22 : 847288609443*t ≤ 1525878906250*q
  · exact from_row (46566128730773925781250,26588814358957503287787) (1525878906250,847288609443) [(2,2),(15,11),(18,13),(21,15),(24,17),(37,26),(40,28),(43,30),(56,39),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h23 : 27*t ≤ 50*q
  · exact from_row (1525878906250,847288609443) (50,27) [(2,2),(15,11),(18,13),(21,15),(34,24),(37,26),(40,28),(43,30),(56,39),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h24 : 984770902183611232881*t ≤ 1862645149230957031250*q
  · exact from_row (50,27) (1862645149230957031250,984770902183611232881) [(12,9),(15,11),(18,13),(21,15),(34,24),(37,26),(40,28),(43,30),(56,39),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h25 : 31381059609*t ≤ 61035156250*q
  · exact from_row (1862645149230957031250,984770902183611232881) (61035156250,31381059609) [(12,9),(15,11),(18,13),(21,15),(34,24),(37,26),(40,28),(53,37),(56,39),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h26 : 1144561273430837494885949696427*t ≤ 2273736754432320594787597656250*q
  · exact from_row (61035156250,31381059609) (2273736754432320594787597656250,1144561273430837494885949696427) [(12,9),(15,11),(18,13),(31,22),(34,24),(37,26),(40,28),(53,37),(56,39),(59,41),(62,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h27 : 36472996377170786403*t ≤ 74505805969238281250*q
  · exact from_row (2273736754432320594787597656250,1144561273430837494885949696427) (74505805969238281250,36472996377170786403) [(9,7),(12,9),(15,11),(18,13),(31,22),(34,24),(37,26),(40,28),(53,37),(56,39),(59,41)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h28 : 1162261467*t ≤ 2441406250*q
  · exact from_row (74505805969238281250,36472996377170786403) (2441406250,1162261467) [(9,7),(12,9),(15,11),(18,13),(31,22),(34,24),(37,26),(50,35),(53,37),(56,39),(59,41)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h29 : 42391158275216203514294433201*t ≤ 90949470177292823791503906250*q
  · exact from_row (2441406250,1162261467) (90949470177292823791503906250,42391158275216203514294433201) [(9,7),(12,9),(15,11),(28,20),(31,22),(34,24),(37,26),(50,35),(53,37),(56,39),(59,41)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h30 : 1350851717672992089*t ≤ 2980232238769531250*q
  · exact from_row (90949470177292823791503906250,42391158275216203514294433201) (2980232238769531250,1350851717672992089) [(6,5),(9,7),(12,9),(15,11),(28,20),(31,22),(34,24),(37,26),(50,35),(53,37),(56,39)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h31 : 43046721*t ≤ 97656250*q
  · exact from_row (2980232238769531250,1350851717672992089) (97656250,43046721) [(6,5),(9,7),(12,9),(15,11),(28,20),(31,22),(34,24),(47,33),(50,35),(53,37),(56,39)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h32 : 1570042899082081611640534563*t ≤ 3637978807091712951660156250*q
  · exact from_row (97656250,43046721) (3637978807091712951660156250,1570042899082081611640534563) [(6,5),(9,7),(12,9),(25,18),(28,20),(31,22),(34,24),(47,33),(50,35),(53,37),(56,39)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h33 : 50031545098999707*t ≤ 119209289550781250*q
  · exact from_row (3637978807091712951660156250,1570042899082081611640534563) (119209289550781250,50031545098999707) [(3,3),(6,5),(9,7),(12,9),(25,18),(28,20),(31,22),(34,24),(47,33),(50,35),(53,37)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h34 : 1594323*t ≤ 3906250*q
  · exact from_row (119209289550781250,50031545098999707) (3906250,1594323) [(3,3),(6,5),(9,7),(12,9),(25,18),(28,20),(31,22),(44,31),(47,33),(50,35),(53,37)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h35 : 58149737003040059690390169*t ≤ 145519152283668518066406250*q
  · exact from_row (3906250,1594323) (145519152283668518066406250,58149737003040059690390169) [(3,3),(6,5),(9,7),(22,16),(25,18),(28,20),(31,22),(44,31),(47,33),(50,35),(53,37)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h36 : 59049*t ≤ 156250*q
  · exact from_row (145519152283668518066406250,58149737003040059690390169) (156250,59049) [(0,1),(3,3),(6,5),(9,7),(22,16),(25,18),(28,20),(44,31),(47,33),(50,35),(63,44)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h37 : 68630377364883*t ≤ 190734863281250*q
  · exact from_row (156250,59049) (190734863281250,68630377364883) [(0,1),(3,3),(6,5),(19,14),(22,16),(25,18),(28,20),(41,29),(44,31),(47,33),(63,44)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h38 : 79766443076872509863361*t ≤ 232830643653869628906250*q
  · exact from_row (190734863281250,68630377364883) (232830643653869628906250,79766443076872509863361) [(0,1),(3,3),(19,14),(22,16),(25,18),(38,27),(41,29),(44,31),(47,33),(60,42),(63,44)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h39 : 81*t ≤ 250*q
  · exact from_row (232830643653869628906250,79766443076872509863361) (250,81) [(0,1),(3,3),(16,12),(19,14),(22,16),(38,27),(41,29),(44,31),(57,40),(60,42),(63,44)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h40 : 94143178827*t ≤ 305175781250*q
  · exact from_row (250,81) (305175781250,94143178827) [(0,1),(13,10),(16,12),(19,14),(22,16),(35,25),(38,27),(41,29),(57,40),(60,42),(63,44)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h41 : 3*t ≤ 10*q
  · exact from_row (305175781250,94143178827) (10,3) [(0,1),(13,10),(16,12),(19,14),(32,23),(35,25),(38,27),(41,29),(54,38),(57,40),(60,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h42 : 109418989131512359209*t ≤ 372529029846191406250*q
  · exact from_row (10,3) (372529029846191406250,109418989131512359209) [(10,8),(13,10),(16,12),(19,14),(32,23),(35,25),(38,27),(41,29),(54,38),(57,40),(60,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h43 : 3486784401*t ≤ 12207031250*q
  · exact from_row (372529029846191406250,109418989131512359209) (12207031250,3486784401) [(10,8),(13,10),(16,12),(19,14),(32,23),(35,25),(38,27),(51,36),(54,38),(57,40),(60,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h44 : 127173474825648610542883299603*t ≤ 454747350886464118957519531250*q
  · exact from_row (12207031250,3486784401) (454747350886464118957519531250,127173474825648610542883299603) [(10,8),(13,10),(16,12),(29,21),(32,23),(35,25),(38,27),(51,36),(54,38),(57,40),(60,42)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h45 : 4052555153018976267*t ≤ 14901161193847656250*q
  · exact from_row (454747350886464118957519531250,127173474825648610542883299603) (14901161193847656250,4052555153018976267) [(7,6),(10,8),(13,10),(16,12),(29,21),(32,23),(35,25),(38,27),(51,36),(54,38),(57,40)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h46 : 129140163*t ≤ 488281250*q
  · exact from_row (14901161193847656250,4052555153018976267) (488281250,129140163) [(7,6),(10,8),(13,10),(16,12),(29,21),(32,23),(35,25),(48,34),(51,36),(54,38),(57,40)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h47 : 4710128697246244834921603689*t ≤ 18189894035458564758300781250*q
  · exact from_row (488281250,129140163) (18189894035458564758300781250,4710128697246244834921603689) [(7,6),(10,8),(13,10),(26,19),(29,21),(32,23),(35,25),(48,34),(51,36),(54,38),(57,40)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h48 : 150094635296999121*t ≤ 596046447753906250*q
  · exact from_row (18189894035458564758300781250,4710128697246244834921603689) (596046447753906250,150094635296999121) [(4,4),(7,6),(10,8),(13,10),(26,19),(29,21),(32,23),(35,25),(48,34),(51,36),(54,38)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h49 : 4782969*t ≤ 19531250*q
  · exact from_row (596046447753906250,150094635296999121) (19531250,4782969) [(4,4),(7,6),(10,8),(13,10),(26,19),(29,21),(32,23),(45,32),(48,34),(51,36),(54,38)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h50 : 174449211009120179071170507*t ≤ 727595761418342590332031250*q
  · exact from_row (19531250,4782969) (727595761418342590332031250,174449211009120179071170507) [(4,4),(7,6),(10,8),(23,17),(26,19),(29,21),(32,23),(45,32),(48,34),(51,36),(54,38)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h51 : 5559060566555523*t ≤ 23841857910156250*q
  · exact from_row (727595761418342590332031250,174449211009120179071170507) (23841857910156250,5559060566555523) [(1,2),(4,4),(7,6),(10,8),(23,17),(26,19),(29,21),(32,23),(45,32),(48,34),(51,36)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h52 : 177147*t ≤ 781250*q
  · exact from_row (23841857910156250,5559060566555523) (781250,177147) [(1,2),(4,4),(7,6),(10,8),(23,17),(26,19),(29,21),(42,30),(45,32),(48,34),(51,36)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h53 : 6461081889226673298932241*t ≤ 29103830456733703613281250*q
  · exact from_row (781250,177147) (29103830456733703613281250,6461081889226673298932241) [(1,2),(4,4),(7,6),(20,15),(23,17),(26,19),(29,21),(42,30),(45,32),(48,34),(51,36)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h54 : 205891132094649*t ≤ 953674316406250*q
  · exact from_row (29103830456733703613281250,6461081889226673298932241) (953674316406250,205891132094649) [(1,2),(4,4),(7,6),(20,15),(23,17),(26,19),(29,21),(42,30),(45,32),(48,34),(61,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h55 : 6561*t ≤ 31250*q
  · exact from_row (953674316406250,205891132094649) (31250,6561) [(1,2),(4,4),(7,6),(20,15),(23,17),(26,19),(39,28),(42,30),(45,32),(48,34),(61,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  by_cases h56 : 239299329230617529590083*t ≤ 1164153218269348144531250*q
  · exact from_row (31250,6561) (1164153218269348144531250,239299329230617529590083) [(1,2),(4,4),(17,13),(20,15),(23,17),(26,19),(39,28),(42,30),(45,32),(48,34),(61,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)
  exact from_row (1164153218269348144531250,239299329230617529590083) (5,1) [(1,2),(4,4),(17,13),(20,15),(23,17),(26,19),(39,28),(42,30),(45,32),(58,41),(61,43)]
      (by decide) (by decide) (by dsimp; omega) (by dsimp; omega) (by decide +kernel)

theorem empty_in_64 (s : ℕ) : ∃ S : Finset ℕ, 11 ≤ S.card ∧
    ∀ j ∈ S, j < 64 ∧ blocked s j := in_scales partial64 s

end SwingStripData

end OMA.A196750Small

theorem OMA.solution : OMA.R_oeis_a196750_R1.H1 := OMA.A196750Small.SwingSmall.initial
