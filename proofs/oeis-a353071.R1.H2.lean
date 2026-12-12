import OMAReductions.R_oeis_a353071_R1

/-! # The small-nullity formulas for square Lights Out boards

The toggle matrix, nullity and worstCost are the definitions of the
Left to Solve statement for OEIS A353071. The case split and algebraic
reduction are due to @NOELOO6 (R1). The finite boards and part of the
certificate verifier use the H3 proof by @tomkimberlin. William Boyles
studied this question in Most Clicks Problem in Lights Out (arXiv:2201.03452).

The proof derives the Fibonacci gcd formula from open-edge adjacency.
Reflection transports the whole quiet space. Complementary tiles give
lower bounds. For the upper bounds the certificates use only parity
and character orthogonality, so no cap tied to a base multiplicity
is needed. Every calculation is checked by the Lean kernel.
-/

section

namespace LightsOutBridge

open OMA.S_oeis_a353071
open scoped BigOperators Matrix

abbrev Board (n : ℕ) := Cell n → ZMod 2

def Quiet {n : ℕ} (q : Board n) : Prop := (toggleMatrix n).mulVec q = 0

theorem quiet_iff_same {n : ℕ} {a b : Board n} :
    Quiet (b - a) ↔ (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a := by
  rw [Quiet, Matrix.mulVec_sub, sub_eq_zero]

theorem worstCost_le_of_quiet {n k : ℕ}
    (h : ∀ a : Board n, ∃ q : Board n, Quiet q ∧ weight (a + q) ≤ k) :
    worstCost n ≤ k := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  obtain ⟨q, hq, hk⟩ := h a
  apply le_trans (csInf_le (OrderBot.bddBelow _) ?_) hk
  refine ⟨a + q, ?_, rfl⟩
  simpa [Matrix.mulVec_add, Quiet] using congrArg ((toggleMatrix n).mulVec a + ·) hq

theorem le_worstCost_of_quiet {n k : ℕ}
    (h : ∃ a : Board n, ∀ q : Board n, Quiet q → k ≤ weight (a + q)) :
    k ≤ worstCost n := by
  obtain ⟨a,ha⟩ := h
  unfold worstCost
  apply le_csSup_of_le (Set.finite_range _).bddAbove (Set.mem_range_self a)
  change k ≤ sInf { d : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = d }
  apply le_csInf (s := { d : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = d }) ⟨weight a,a,rfl,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  simpa only [add_sub_cancel] using ha (b - a) (quiet_iff_same.mpr hb)

theorem worstCost_eq_of_quiet {n k : ℕ}
    (hu : ∀ a : Board n, ∃ q : Board n, Quiet q ∧ weight (a + q) ≤ k)
    (hl : ∃ a : Board n, ∀ q : Board n, Quiet q → k ≤ weight (a + q)) :
    worstCost n = k := le_antisymm (worstCost_le_of_quiet hu) (le_worstCost_of_quiet hl)

theorem binary_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

def bitWeight (z : ZMod 2) : ℕ := if z = 0 then 0 else 1

theorem weight_eq_sum {n : ℕ} (a : Board n) : weight a = ∑ c, bitWeight (a c) := by
  classical
  simp only [weight, Finset.card_filter, bitWeight, ite_not]

def columnBound {n m : ℕ} (q : Fin m → Board n) (c : Cell n) : ℕ :=
  max (∑ t, bitWeight (q t c)) (∑ t, bitWeight (1 + q t c))

/- A finite family of quiet translates gives a covering-radius upper bound by averaging
one cell at a time. The family need not enumerate the complete quiet space. -/
theorem worstCost_le_of_columns {n m k : ℕ} (hm : 0 < m) (q : Fin m → Board n)
    (hq : ∀ t, Quiet (q t)) (hcol : ∑ c, columnBound q c ≤ m * k) : worstCost n ≤ k := by
  apply worstCost_le_of_quiet
  intro a
  have hsum : ∑ t, weight (a + q t) ≤ m * k := by
    simp_rw [weight_eq_sum]
    rw [Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum fun c _ => ?_) hcol
    change ∑ t, bitWeight (a c + q t c) ≤ columnBound q c
    rcases binary_cases (a c) with h | h
    · simp [h, columnBound]
    · simp [h, columnBound]
  by_contra! hn
  have hgt : m * k < ∑ t, weight (a + q t) := by
    calc
      m * k = ∑ _t : Fin m, k := by simp
      _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,hm⟩⟩)
        (fun t _ => hn (q t) (hq t))
  omega

/- An involution pairs the movable cells. If every quiet vector is constant on
each pair, and the witness chooses one of them, all translates have the same weight. -/
theorem weight_translate_paired {n : ℕ} (a q : Board n) (p : Cell n → Cell n)
    (hp : Function.Involutive p) (hpair : ∀ c, q c ≠ 0 → q (p c) = q c ∧ a (p c) = a c + 1) :
    weight (a + q) = weight a := by
  classical
  let f : Cell n → Cell n := fun c => if q c = 0 then c else p c
  have hf : Function.Involutive f := by
    intro c
    by_cases h : q c = 0
    · simp [f,h]
    · have h' : q (p c) ≠ 0 := (hpair c h).1 ▸ h
      simp [f,h,h',hp c]
  let e := hf.toPerm f
  have he (c : Cell n) : (a + q) c = a (e c) := by
    change a c + q c = a (if q c = 0 then c else p c)
    rcases binary_cases (q c) with h | h
    · simp [h]
    · have hn : q c ≠ 0 := by simp [h]
      simp [h, (hpair c hn).2]
  simp_rw [weight_eq_sum, he]
  exact Equiv.sum_comp e (fun c => bitWeight (a c))

theorem quiet_orthogonal {n : ℕ} {q : Board n} (hq : Quiet q) (z : Board n) :
    q ⬝ᵥ (toggleMatrix n).mulVec z = 0 := by
  have hs : (toggleMatrix n).transpose = toggleMatrix n := by
    funext c d
    simp only [Matrix.transpose_apply, toggleMatrix, Nat.dist_comm d.1.val c.1.val,
      Nat.dist_comm d.2.val c.2.val]
  rw [← hs, Matrix.dotProduct_transpose_mulVec]
  change z ⬝ᵥ (toggleMatrix n).mulVec q = 0
  rw [hq, dotProduct_zero]

def target {n : ℕ} (p : Cell n → Cell n) (i : Cell n) : Board n :=
  if p i = i then Pi.single i 1 else Pi.single i 1 - Pi.single (p i) 1

theorem le_worstCost_of_pairs {n : ℕ} (a : Board n) (p : Cell n → Cell n)
    (hp : Function.Involutive p) (ha : ∀ i, p i ≠ i → a (p i) = a i + 1)
    (z : Cell n → Board n) (hz : ∀ i, (toggleMatrix n).mulVec (z i) = target p i) :
    weight a ≤ worstCost n := by
  apply le_worstCost_of_quiet
  refine ⟨a, fun q hq => ?_⟩
  apply le_of_eq
  symm
  apply weight_translate_paired a q p hp
  intro c hc
  have h := quiet_orthogonal hq (z c)
  rw [hz, target] at h
  by_cases hf : p c = c
  · simp [hf, dotProduct_single] at h
    exact (hc h).elim
  · simp [hf, dotProduct_sub, dotProduct_single] at h
    exact ⟨(sub_eq_zero.mp h).symm, ha c hf⟩

/- Coordinate index clipped to the finite board. -/
def cellAt (n r s : ℕ) : Finset (Cell n) :=
  if hr : r < n then if hs : s < n then { (⟨r,hr⟩, ⟨s,hs⟩) } else ∅ else ∅

def neighbors {n : ℕ} (c : Cell n) : Finset (Cell n) :=
  {c} ∪ cellAt n (c.1.val+1) c.2.val ∪ cellAt n (c.1.val-1) c.2.val ∪
    cellAt n c.1.val (c.2.val+1) ∪ cellAt n c.1.val (c.2.val-1)

theorem mem_cellAt {n r s : ℕ} (d : Cell n) : d ∈ cellAt n r s ↔ d.1.val = r ∧ d.2.val = s := by
  obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := d
  simp only [cellAt]
  split_ifs <;> simp_all [Prod.mk.injEq, Fin.ext_iff] <;> omega

theorem mem_neighbors {n : ℕ} (c d : Cell n) :
    d ∈ neighbors c ↔ Nat.dist c.1.val d.1.val + Nat.dist c.2.val d.2.val ≤ 1 := by
  simp only [neighbors, Finset.mem_union, Finset.mem_singleton, mem_cellAt, Prod.ext_iff,
    Fin.ext_iff, Nat.dist]
  omega

theorem mulVec_apply_neighbors {n : ℕ} (a : Board n) (i : Cell n) :
    (toggleMatrix n).mulVec a i = ∑ j ∈ neighbors i, a j := by
  simp only [Matrix.mulVec, dotProduct, toggleMatrix, ← mem_neighbors, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end LightsOutBridge

end

section

/- Finite, kernel-checked certificates for the 5 × 5 board. The quiet
translates bound all boards by averaging. Dual witnesses certify that each
movable pair always changes together and fixed coordinates never change. -/

namespace LightsOutBridge.Side5

open OMA.S_oeis_a353071
open scoped BigOperators


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bits (b : ℕ) (c : Cell 5) : ZMod 2 :=
  if b.testBit (c.1.val * 5 + c.2.val) then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def quietBoards : Array ℕ :=
  #[0, 15396526, 22708917, 28339227]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q (t : Fin 4) : Board 5 := bits quietBoards[t.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partnerTable : Array ℕ :=
  #[4, 3, 5, 1, 0, 2, 6, 9, 8, 7, 11, 10, 12, 14, 13, 17, 16, 15, 18, 22, 24, 23, 19, 21, 20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p (i : Cell 5) : Cell 5 :=
  let j := partnerTable[i.1.val * 5 + i.2.val]!
  (Fin.ofNat 5 (j / 5), Fin.ofNat 5 j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def a : Board 5 := bits 4044231

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualBoards : Array ℕ :=
  #[3290808, 7696412, 2335593, 7696412, 3290808, 2335593, 2335594, 1152452, 6612420, 1152452, 5690128, 5690128, 3290678, 1152724, 1152724, 4674320, 4673100, 4674320, 4678950, 7801149, 3856536, 7347548, 7801149, 7347548, 3856536]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z (i : Cell 5) : Board 5 := bits dualBoards[i.1.val * 5 + i.2.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q_quiet (t : Fin 4) : Quiet (q t) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ s : Fin 4, ∀ d : Cell 5, ∑ j ∈ neighbors d, q s j = 0) t c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_valid (i : Cell 5) : (toggleMatrix 5).mulVec (z i) = target p i := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ h d : Cell 5, (∑ j ∈ neighbors d, z h j) = target p h d) i c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem worstCost_eq : worstCost 5 = 15 := by
  apply le_antisymm
  · apply worstCost_le_of_columns (m := 4) (by decide) q q_quiet
    decide
  · have hinv : ∀ i, p (p i) = i := by decide
    have ha : ∀ i, p i ≠ i → a (p i) = a i + 1 := by decide
    have hw : weight a = 15 := by decide
    rw [← hw]
    exact le_worstCost_of_pairs a p hinv ha z dual_valid

end LightsOutBridge.Side5

end

section

/- Finite, kernel-checked certificates for the 11 × 11 board. The quiet
translates bound all boards by averaging. Dual witnesses certify that each
movable pair always changes together and fixed coordinates never change. -/

namespace LightsOutBridge.Side11

open OMA.S_oeis_a353071
open scoped BigOperators


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bits (b : ℕ) (c : Cell 11) : ZMod 2 :=
  if b.testBit (c.1.val * 11 + c.2.val) then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def quietBoards : Array ℕ :=
  #[0, 2302827867051943761437730220617639989, 89717418003068402201305526535940165, 2215919723876207005123689746503385200, 2085017488825968732331185691836762269, 218347946740962599970468561976909992, 1997901450883792501828178289105576152, 307847328578756948852153350433147117, 338076419015095708639171429659341060, 2630513987206244612556252709998450993, 417231772120008301041179226099358017, 2553823107965401493969430613400826228, 2412211760328867721332776103255947673, 555922375705821867362054104211853740, 2335647645886012721498412621157913052, 635214635007557157647174324614232553, 1595203118310843538957094530974323223, 709959761627344487346666123569117730, 1508341878139313149777582678331030098, 799549146657755166976934714516755047, 844860804078914169586879018443397770, 1460109476667433940851858742372004543, 934323424311336571217406171070706383, 1373111330299081013036517289587088122, 1921918217886856224458713901323117331, 1047055018665317610485563448554408742, 1845264100251385053123049440554421078, 1126092480196406900199905295048156003, 1182113250203861402654000054453054350, 1786971623931586475645613661923869627, 1261358606501390325804591653384471499, 1710535542461389198382287115414137854, 1356197684882850880882448855095948308, 990179261504158673882556503122222113, 1435484712552963854126447843610123345, 913620056828515776890442774778016868, 772333388993375176999443310103690377, 1574499995940170593192977767193171132, 695637278120909741371499981617861836, 1653660258812295288437235317387017465, 1683232183111032930297032446374167824, 1327604058593135421570506210858233125, 1772736474716039382020966988584234325, 1240482789019336874026377576238843232, 1109256196032115642687089954236042637, 1901042645516950621243346456689026488, 1022352962623590989215299233875617224, 1990754831888396706403530751336762877, 280549089445495315135426272453731843, 2064141881793797812079249451997859382, 204107776343675720830978494055796294, 2143392147858538838072090804683105907, 2199088559929010381979401996751826590, 145490942086894184806759148089067179, 2278120789828477354652622611357370075, 68841734218635116313344441074200302, 618295869374384097147840486415030023, 2391508504260726315701668535143399218, 531302632773243272174748787383942978, 2480965892861526400291074455882504055, 2526602230084078575646673805279698842, 483394911102757235994679896895469487, 2616196524881701358119192149981165535, 396528439299604529774046812363972586]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q (t : Fin 64) : Board 11 := bits quietBoards[t.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partnerTable : Array ℕ :=
  #[48, 9, 52, 7, 44, 49, 54, 3, 46, 1, 50, 17, 20, 33, 18, 21, 34, 11, 14, 35, 12, 15, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 13, 16, 19, 36, 43, 42, 41, 40, 39, 38, 37, 4, 53, 8, 51, 0, 5, 10, 47, 2, 45, 6, 59, 58, 57, 56, 55, 60, 65, 64, 63, 62, 61, 114, 75, 118, 73, 110, 115, 120, 69, 112, 67, 116, 83, 82, 81, 80, 79, 78, 77, 84, 101, 104, 107, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 105, 108, 85, 106, 109, 86, 99, 102, 87, 100, 103, 70, 119, 74, 117, 66, 71, 76, 113, 68, 111, 72]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p (i : Cell 11) : Cell 11 :=
  let j := partnerTable[i.1.val * 11 + i.2.val]!
  (Fin.ofNat 11 (j / 11), Fin.ofNat 11 j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def a : Board 11 := bits 12997875219508537354123245630651775

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualBoards : Array ℕ :=
  #[3896761971584269550575065143217595, 9092866425861042611522238323884140, 3896761971584269550572725155702797, 36372735521648025172886465994359211, 8602527758, 35068319345030822882253897445228651, 8802538095488, 36372735521648025172886465994359211, 3896761971584269550574962290599256, 9092866425861042611522238323884140, 3896761971584269550574377781308981, 25995737199428399687009380951851328, 12997868444745132274179776611484288, 4200449, 40269494398376293550957134939139150, 1299977240075901080888574278805845, 10402351364145127167829333980887170, 25995737199428399687009380951851328, 40269494398376293550957134939139150, 20804702728290328230650997935824145, 12997868444745132274179776611484288, 1299977240075901080888574278805845, 16885756544637489586875203252784877, 36372735521648025172886465993316012, 18186367606232660440597338473926157, 9092866425861042611522238323638704, 3896761971584269550574927939120565, 36372735521648025172886465994293723, 3896761971584269550574927939120565, 9092866425861042611522238323638704, 18186367606232660440597338473926157, 36372735521648025172886465993316012, 16885756544637489586875203252784877, 4200449, 10402351364145127167829333980887170, 20804702728290328230650997935824145, 10402351364145127167829333955764360, 5201175681996932041210797761194053, 2600587686331371598040447410470944, 1299977240075901080888573471860757, 37670174363255517635850955982483150, 1299977240075901080888573471860757, 2600587686331371598040447410470944, 5201175681996932041210797761194053, 8602527758, 36372735521648025172890873708496752, 3896761971584269550574962290599256, 9092866425861042611523407376029367, 3896761971584269550575065143217595, 35068319345030822882253897445228651, 3896761971584269550574377781308981, 9092866425861042611523407376029367, 3896761971584269550572725155702797, 36372735521648025172890873708496752, 8802538095488, 20804702728290328230351475787394373, 29887425473459422039162569042308334, 25995737199428399687079698085095765, 29887425473459422039162569042308334, 20804702728290328230351475787394373, 12997868444745132274741763989266984, 6498617000691067584682933074183504, 2600587686331371604808490702045728, 1299977240075901085397676029226005, 2600587686331371604808490702045728, 6498617000691067584682933074183504, 18176209059978612464847513731465216, 9092866425861061008745469884516203, 17048293265193957380355651818655062, 36372735521648020847957489565896823, 3897396105613667275303621975115195, 35048012156048955061464725857781424, 4546274641370452870532692355722805, 36372735521648020847957489565896823, 16888292462539820171798257747369987, 9092866425861061008745469884516203, 18226981984196356549512891030219662, 4804336876464783868944, 27293176042851787729314789283474670, 27293176042848395795209696013101397, 27293176042849870743455625536056910, 27293176042848395795209696013101397, 27293176042851787729314789283474670, 4804336876464783868944, 27293176042858718704386717775908550, 25995735962981711541880250277420049, 40269484506974175064980984677504076, 25995816524309670740941952578073620, 3896762126289263126412995623821368, 9092866503666674696020647628509292, 18186367644361229059460923432405206, 36372735501073541451938007992058283, 16885756532534646937612333659227579, 9092866421019432045238146815035163, 16885756532534646937612333659227579, 36372735501073541451938007992058283, 18186367644361229059460923432405206, 9092866503666674696020647628509292, 3896762126289263126412995623821368, 1299996771348434061378972089493845, 12998026553948533044795112554889856, 25995735962981711541880250277420049, 40269531561398095193337194886966350, 25996049391284787873356029338779968, 40269484506974175064980984677504076, 1299996771348434061378972089493845, 40269531561398095193337194886966350, 25995816524309670740941952578073620, 12998026553948533044795112554889856, 25996049391284787873356029338779968, 3897396105613667275303621975115195, 36696538835005994846795746850969260, 16888292462539820171798257747369987, 9169055523371234436046318583431600, 18176209059978612464847513731465216, 35048012156048955061464725857781424, 18226981984196356549512891030219662, 9169055523371234436046318583431600, 17048293265193957380355651818655062, 36696538835005994846795746850969260, 4546274641370452870532692355722805]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z (i : Cell 11) : Board 11 := bits dualBoards[i.1.val * 11 + i.2.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q_quiet (t : Fin 64) : Quiet (q t) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ s : Fin 64, ∀ d : Cell 11, ∑ j ∈ neighbors d, q s j = 0) t c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_valid (i : Cell 11) : (toggleMatrix 11).mulVec (z i) = target p i := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ h d : Cell 11, (∑ j ∈ neighbors d, z h j) = target p h d) i c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem worstCost_eq : worstCost 11 = 65 := by
  apply le_antisymm
  · apply worstCost_le_of_columns (m := 64) (by decide) q q_quiet
    decide
  · have hinv : ∀ i, p (p i) = i := by decide
    have ha : ∀ i, p i ≠ i → a (p i) = a i + 1 := by decide
    have hw : weight a = 65 := by decide
    rw [← hw]
    exact le_worstCost_of_pairs a p hinv ha z dual_valid

end LightsOutBridge.Side11

end

section

/- Certification of a whole binary kernel by parallel row-space witnesses. Each
site carries one bit for every dual witness, so each grid-neighbor XOR checks one
site in every row-space identity at once. -/

namespace LightsOutBridge

open OMA.S_oeis_a353071
open scoped BigOperators Matrix

def cellId {n : ℕ} (c : Cell n) : ℕ := (finProdFinEquiv c).val

theorem cellId_injective {n : ℕ} : Function.Injective (@cellId n) :=
  fun _ _ h => finProdFinEquiv.injective (Fin.ext h)

def bitAt (b i : ℕ) : ZMod 2 := if b.testBit i then 1 else 0

def maskBoard {n : ℕ} (b : ℕ) : Board n := fun c => bitAt b (cellId c)

theorem bitAt_xor (x y i : ℕ) : bitAt (x ^^^ y) i = bitAt x i + bitAt y i := by
  simp only [bitAt, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

def xorFold {ι : Type*} (s : Finset ι) (b : ι → ℕ) : ℕ := s.fold (· ^^^ ·) 0 b

theorem bitAt_fold {ι : Type*} (s : Finset ι) (b : ι → ℕ) (i : ℕ) :
    bitAt (xorFold s b) i = ∑ j ∈ s, bitAt (b j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xorFold, bitAt]
  | insert j s hj ih => simpa [xorFold, hj, bitAt_xor] using congrArg (bitAt (b j) i + ·) ih

def generator {d n : ℕ} (masks : Fin d → ℕ) : Fin d → Board n := fun j => maskBoard (masks j)

def combine {d n : ℕ} (B : Fin d → Board n) (x : Fin d → ZMod 2) : Board n :=
  ∑ j, x j • B j

theorem quiet_combine {d n : ℕ} {B : Fin d → Board n} (h : ∀ j, Quiet (B j))
    (x : Fin d → ZMod 2) : Quiet (combine B x) := by
  change (toggleMatrix n).mulVec (∑ j, x j • B j) = 0
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, show ∀ j, (toggleMatrix n).mulVec (B j) = 0 from h,
    smul_zero, Finset.sum_const_zero]

/- All dual objectives together, transposed into one mask per grid site. -/
def targetColumn {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ) (c : Cell n) : ℕ :=
  2 ^ cellId c ^^^ xorFold (Finset.univ.filter (fun j => anchors j = c)) masks

theorem bitAt_target {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ) (c i : Cell n) :
    bitAt (targetColumn anchors masks c) (cellId i) =
      (Pi.single i (1 : ZMod 2) + ∑ j, (generator masks j i) • Pi.single (anchors j) (1 : ZMod 2) : Board n) c := by
  rw [targetColumn, bitAt_xor, bitAt_fold, Finset.sum_filter, Pi.add_apply, Finset.sum_apply]
  congr 1
  · by_cases h : i = c
    · subst i
      simp [bitAt]
    · have h' : cellId c ≠ cellId i := fun hh => h ((cellId_injective hh).symm)
      simp [bitAt, Nat.testBit_two_pow_of_ne h', Pi.single_eq_of_ne (Ne.symm h)]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : anchors j = c
    · simp [h, generator, maskBoard]
    · simp [h]

theorem dual_row {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ)
    (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c) (i : Cell n) :
    (toggleMatrix n).mulVec (fun c => bitAt (dual c) (cellId i)) =
      Pi.single i 1 + ∑ j, (generator masks j i) • Pi.single (anchors j) (1 : ZMod 2) := by
  funext c
  rw [mulVec_apply_neighbors, ← bitAt_fold, h, bitAt_target]

/- A checked packed dual certificate recovers any quiet board from its values at
the chosen anchor cells. -/
theorem quiet_reconstruction {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ) (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c)
    {q : Board n} (hq : Quiet q) : q = combine (generator masks) (q ∘ anchors) := by
  funext i
  have hh := quiet_orthogonal hq (fun c => bitAt (dual c) (cellId i))
  rw [dual_row anchors masks dual h i, dotProduct_add, dotProduct_single, mul_one, dotProduct_sum] at hh
  simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hh
  change q i = (∑ j, (q ∘ anchors) j • generator masks j) i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have hadd : ∀ z : ZMod 2, -z = z := by decide
  have he := neg_eq_iff_add_eq_zero.mpr hh
  rw [hadd] at he
  simpa only [mul_comm] using he

theorem quiet_iff_span {d n : ℕ} (anchors : Fin d → Cell n) (masks : Fin d → ℕ)
    (dual : Cell n → ℕ) (h : ∀ c, xorFold (neighbors c) dual = targetColumn anchors masks c)
    (hB : ∀ j, Quiet (generator (n := n) masks j)) (q : Board n) :
    Quiet q ↔ ∃ x : Fin d → ZMod 2, q = combine (generator masks) x := by
  constructor
  · exact fun hq => ⟨_, quiet_reconstruction anchors masks dual h hq⟩
  · rintro ⟨x,rfl⟩
    exact quiet_combine hB x

end LightsOutBridge

end

section

/- A byte lookup computes the Hamming weight of the first `k` bits in a natural
number. The lookup and the base-256 decomposition are both proved in Lean. -/
namespace LightsOutBridge
open OMA.S_oeis_a353071

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def lowCount (k b : ℕ) : ℕ := ∑ i ∈ Finset.range k, (b.testBit i).toNat

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def byteTable : Array ℕ := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 7, 6, 7, 7, 8]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem byteTable_correct (b : ℕ) : byteTable[b % 256]! = lowCount 8 b := by
  have h : ∀ x : Fin 256, byteTable[x.val]! = lowCount 8 x.val := by decide
  rw [h ⟨b % 256, Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  change (((b % 2 ^ 8).testBit i).toNat) = _
  rw [Nat.testBit_mod_two_pow b 8 i]
  simp [hi']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lowCount_add (k m b : ℕ) :
    lowCount (k + m) b = lowCount k b + lowCount m (b >>> k) := by
  simp [lowCount, Finset.sum_range_add, Nat.testBit_shiftRight]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def byteChunks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, b => byteTable[b % 256]! + byteChunks q (b >>> 8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem byteChunks_eq (q b : ℕ) : byteChunks q b = lowCount (8 * q) b := by
  induction q generalizing b with
  | zero => simp [byteChunks, lowCount]
  | succ q ih =>
    rw [byteChunks, byteTable_correct, ih, Nat.mul_succ, Nat.add_comm (8 * q) 8, lowCount_add]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def packedWeight (k b : ℕ) : ℕ :=
  byteChunks (k / 8) b + lowCount (k % 8) (b >>> (8 * (k / 8)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem packedWeight_eq (k b : ℕ) : packedWeight k b = lowCount k b := by
  rw [packedWeight, byteChunks_eq, ← lowCount_add, Nat.div_add_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem weight_of_mask {n : ℕ} (b : ℕ) :
    weight (fun c : Cell n => if b.testBit (finProdFinEquiv c).val then 1 else 0) =
      packedWeight (n*n) b := by
  rw [weight_eq_sum, packedWeight_eq, lowCount,
    ← Fin.sum_univ_eq_sum_range (fun i => (b.testBit i).toNat)]
  calc
    _ = ∑ i : Cell n, (b.testBit (finProdFinEquiv i).val).toNat := by
      apply Finset.sum_congr rfl
      intro i _
      cases b.testBit (finProdFinEquiv i).val <;> rfl
    _ = _ := Equiv.sum_comp finProdFinEquiv (fun i : Fin (n*n) => (b.testBit i.val).toNat)

end LightsOutBridge

end

section

/- A packed binary recursion checks every translate of one explicit press
pattern by the known quiet generators. It gives a lower bound for the radius
when completeness of those generators is certified. -/

namespace LightsOutBridge

open OMA.S_oeis_a353071

/- Branch on skipping or using each row mask. -/
def allHeavy (w k : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → Bool
  | 0, _, b => decide (k ≤ packedWeight w b)
  | d+1, masks, b =>
    allHeavy w k (d := d) (fun i => masks i.succ) b &&
    allHeavy w k (d := d) (fun i => masks i.succ) (b ^^^ masks 0)

theorem maskBoard_xor {n : ℕ} (x y : ℕ) :
    maskBoard (n := n) (x ^^^ y) = maskBoard x + maskBoard y := by
  funext c
  exact bitAt_xor _ _ _

theorem allHeavy_sound {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (h : allHeavy (n*n) k masks b = true) (x : Fin d → ZMod 2) :
    k ≤ weight ((maskBoard b : Board n) + combine (generator masks) x) := by
  induction d generalizing b with
  | zero =>
    have hweight : k ≤ packedWeight (n*n) b := of_decide_eq_true h
    have hw : weight (maskBoard b : Board n) = packedWeight (n*n) b := weight_of_mask b
    simpa [combine, hw] using hweight
  | succ d ih =>
    have hall := Bool.and_eq_true_iff.mp h
    rw [combine, Fin.sum_univ_succ]
    rcases binary_cases (x 0) with hx | hx
    · rw [hx, zero_smul, zero_add]
      exact ih (fun i => masks i.succ) b hall.1 (fun i => x i.succ)
    · rw [hx, one_smul, ← add_assoc]
      have htail := ih (fun i => masks i.succ) (b ^^^ masks 0) hall.2 (fun i => x i.succ)
      rw [maskBoard_xor] at htail
      exact htail

theorem lower_of_packed_witness {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (complete : ∀ q : Board n, Quiet q → ∃ x, q = combine (generator masks) x)
    (h : allHeavy (n*n) k masks b = true) : k ≤ worstCost n := by
  apply le_worstCost_of_quiet
  refine ⟨maskBoard b, ?_⟩
  intro q hq
  obtain ⟨x, rfl⟩ := complete q hq
  exact allHeavy_sound masks b h x

end LightsOutBridge

end

section

/- Separate the original bits by 10-bit lanes. XOR still tracks board addition,
and reducing the resulting natural modulo 1023 counts the bits modulo 1023. -/
namespace LightsOutBridge
open OMA.S_oeis_a353071

def dilate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => b % 2 + 1024 * dilate k (b/2)

private theorem xor_lanes (a b : ℕ) {u v : ℕ} (hu : u < 1024) (hv : v < 1024) :
    (u + 1024 * a) ^^^ (v + 1024 * b) = (u ^^^ v) + 1024 * (a ^^^ b) := by
  let z := (u + 1024*a) ^^^ (v + 1024*b)
  have h₁ : z % 1024 = u ^^^ v := by
    change (_ ^^^ _) % 2^10 = _
    rw [Nat.xor_mod_two_pow]
    norm_num [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  have h₂ : z / 1024 = a ^^^ b := by
    change (_ ^^^ _) / 2^10 = _
    rw [Nat.xor_div_two_pow]
    norm_num [Nat.add_mul_div_left, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv]
  simpa only [h₁, h₂] using (Nat.mod_add_div z 1024).symm

theorem dilate_xor (k a b : ℕ) : dilate k (a ^^^ b) = dilate k a ^^^ dilate k b := by
  induction k generalizing a b with
  | zero => simp [dilate]
  | succ k ih =>
    rw [dilate, dilate, dilate, xor_lanes _ _ (u := a % 2) (v := b % 2) (by omega) (by omega),
      Nat.xor_div_two, ih]
    exact congrArg (· + _) (Nat.xor_mod_two_pow (n := 1))

private theorem lowCount_succ (k b : ℕ) : lowCount (k+1) b = b%2 + lowCount k (b/2) := by
  rw [show k+1=1+k by omega, lowCount, Finset.sum_range_add]
  simp only [Finset.sum_range_one, Nat.testBit_zero, lowCount]
  have hr : (decide (b%2=1)).toNat = b%2 := by
    by_cases h : b%2=1
    · simp [h]
    · have h0 : b%2=0 := by omega
      simp [h0]
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm, Nat.testBit_succ]

theorem dilate_modEq (k b : ℕ) : dilate k b ≡ lowCount k b [MOD 1023] := by
  induction k generalizing b with
  | zero => simp [dilate, lowCount, Nat.ModEq]
  | succ k ih =>
    rw [dilate, lowCount_succ]
    simpa only [one_mul] using
      (Nat.ModEq.refl (b%2)).add ((show 1024 ≡ 1 [MOD 1023] by decide).mul (ih (b/2)))

def allResidues (k : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → Bool
  | 0, _, b => decide (k ≤ b % 1023)
  | d+1, m, b =>
    allResidues k (d := d) (fun i => m i.succ) b &&
    allResidues k (d := d) (fun i => m i.succ) (b ^^^ m 0)

theorem heavy_of_residues {w k d : ℕ} (m : Fin d → ℕ) (b : ℕ)
    (h : allResidues k (fun i => dilate w (m i)) (dilate w b) = true) :
    allHeavy w k m b = true := by
  induction d generalizing b with
  | zero =>
    apply decide_eq_true
    exact (of_decide_eq_true h : k ≤ dilate w b % 1023) |>.trans <| by
      rw [show dilate w b % 1023 = lowCount w b % 1023 from dilate_modEq w b, packedWeight_eq]
      exact Nat.mod_le _ _
  | succ d ih =>
    apply Bool.and_eq_true_iff.mpr
    have hh := Bool.and_eq_true_iff.mp h
    refine ⟨ih _ _ hh.1, ih _ _ ?_⟩
    simpa only [dilate_xor] using hh.2

end LightsOutBridge

end

section

namespace LightsOutBridge
open OMA.S_oeis_a353071

/- Minimum press count for the solvable board produced by `a`, as it appears
inside the supremum defining the project's `worstCost`. -/
noncomputable def witnessCost {n : ℕ} (a : Board n) : ℕ :=
  sInf {k : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = k}

theorem witnessCost_eq_of_all_translates {n k : ℕ} (a : Board n) (ha : weight a = k)
    (hq : ∀ q : Board n, Quiet q → k ≤ weight (a + q)) : witnessCost a = k := by
  have hmem : k ∈ {v : ℕ | ∃ b : Board n,
      (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = v} :=
    ⟨a, rfl, ha⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hmem)
  apply le_csInf ⟨k, hmem⟩
  rintro _ ⟨b, hb, rfl⟩
  simpa only [add_sub_cancel] using hq (b-a) (quiet_iff_same.mpr hb)

theorem witnessCost_eq_of_packed {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (complete : ∀ q : Board n, Quiet q → ∃ x, q = combine (generator masks) x)
    (h : allHeavy (n*n) k masks b = true) (hw : packedWeight (n*n) b = k) :
    witnessCost (maskBoard b : Board n) = k := by
  apply witnessCost_eq_of_all_translates _ ((weight_of_mask b).trans hw)
  intro q hq
  obtain ⟨x, rfl⟩ := complete q hq
  exact allHeavy_sound masks b h x

end LightsOutBridge

end

section

/- Complete dual certificate for the quiet space of the 4 × 4 Lights Out board.
Mask index is column + 4 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel4

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0xe531, 0xb872, 0xd1e4, 0x7ac8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualTable : Array ℕ := #[0x5310, 0x8720, 0x1e40, 0xac80, 0x3100, 0x7200, 0xe400, 0xc800, 0x1000, 0x2000, 0x4000, 0x8000, 0x0, 0x0, 0x0, 0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 4) : Cell 4 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 4 (k / 4), Fin.ofNat 4 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 4) : ℕ := masksTable[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 4) : ℕ := dualTable[cellId c]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 4) : Quiet (generator (n := 4) masks j) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ t : Fin 4, ∀ c : Cell 4,
    ∑ x ∈ neighbors c, generator masks t x = 0) j c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct : ∀ c : Cell 4, xorFold (neighbors c) dual = targetColumn anchors masks c := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 4) :
    Quiet q ↔ ∃ x : Fin 4 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel4

end

section

namespace LightsOutBridge.Lower4

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x4978

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0x7cbb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 4).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 4,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x40100400000010000100000004010000000001, 0x40000401004000000000001004010000000400, 0x40100001000000000100401004000000100000, 0x100401004000040000401000000040000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 4) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (4*4) 7 Kernel4.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (4*4) (Kernel4.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 4, dilate (4*4) (Kernel4.masks j) = paddedMasks j) i
  rw [hm, show dilate (4*4) witness = 0x100000004000000100001004010040000000 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 7 ≤ worstCost 4 :=
  lower_of_packed_witness Kernel4.masks witness (fun q => (Kernel4.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 4) = 7 :=
  witnessCost_eq_of_packed Kernel4.masks witness (fun q => (Kernel4.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower4

end

section

/- Complete dual certificate for the quiet space of the 9 × 9 Lights Out board.
Mask index is column + 9 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel9

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0x101c1d15dc00775170701, 0xa8d6228ee280d8200e02, 0x50685076446ad471d04, 0x8aed82b80aa358883808, 0x154ab016b7451b4137110, 0xa2dba800eaad6220e020, 0x4171c56ac44dc142c140, 0x2a35a8bb828d80838080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualTable : Array ℕ := #[0xed288d8200e0280c0200, 0x1ac451dc501b0401c0400, 0x1638038ca835088380800, 0x1db05701546b110701000, 0x293fa5f1ac6525e32100, 0x1b75001d55ac441c04000, 0x18d00e38a958883808000, 0x6b5177051b0107010000, 0x17f3d73190f0d03010100, 0x40ac411ac1571d070100, 0x8a3b8a03608038080000, 0x111c6d01da01775130100, 0x1b576f966327e5230100, 0x111c1d55ac441c0400000, 0xb1b4efae898485830100, 0x10705030100004030100, 0xb3594f2d030907030100, 0x1146c041c140c04000000, 0x27bf469ba1370d030100, 0x771406c1007010000000, 0xe32a0d4220e020000000, 0x1c0551ac441c040000000, 0x1921df093828785030100, 0x7556b11070100000000, 0x19f9d13390f0505030100, 0x1dc146c041c0400000000, 0xd8083828180800000000, 0x10070140601000000000, 0x39bac71be12705030100, 0x45adc15ac14705030100, 0xaa358883808000000000, 0x144dc541c000705030100, 0xbb616715030705030100, 0x54ac441c040000000000, 0x28d80838080000000000, 0x10705030100000000000, 0xe0280c0200000000000, 0x1b0401c0400000000000, 0x35088380800000000000, 0x6b110701000000000000, 0xc7954b19010705030100, 0x1ac441c04000000000000, 0x158883808000000000000, 0x1b0107010000000000000, 0xe0a06020000000000000, 0x5018040000000000000, 0x19b4c59b010705030100, 0xb0441b010705030100, 0x33b9471b010705030100, 0x441c0400000000000000, 0x88380800000000000000, 0x110701000000000000000, 0x20e02000000000000000, 0x140c04000000000000000, 0x12b7c51b010705030100, 0x7010000000000000000, 0x1fb5451b010705030100, 0x1c040000000000000000, 0x38080000000000000000, 0x70100000000000000000, 0xe0200000000000000000, 0x1c0400000000000000000, 0x180800000000000000000, 0x10b7451b010705030100, 0x13b7451b010705030100, 0x4000000000000000000, 0x8000000000000000000, 0x10000000000000000000, 0x20000000000000000000, 0x40000000000000000000, 0x80000000000000000000, 0x100000000000000000000, 0x11b7451b010705030100, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 8) : Cell 9 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 9 (k / 9), Fin.ofNat 9 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 8) : ℕ := masksTable[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 9) : ℕ := dualTable[cellId c]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 8) : Quiet (generator (n := 9) masks j) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ t : Fin 8, ∀ c : Cell 9,
    ∑ x ∈ neighbors c, generator masks t x = 0) j c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct : ∀ c : Cell 9, xorFold (neighbors c) dual = targetColumn anchors masks c := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 9) :
    Quiet q ↔ ∃ x : Fin 8 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel9

end

section

namespace LightsOutBridge.Lower9

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x4214a8a061f1d557ed39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0xce47a7673178ca651a21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 9).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 9,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x100000000000000000001004010000000000000010040100001000000000100001000010040100001004010000000000000000000000000000010040100001004010000100001000000000100001004010000000000000010040100000000000000000001, 0x400004000040000000004010000100001004000000000400000000040000400000000040100400004010040000000004000040000000000000000000401000010040000000000000040000000000000000000000004010040000000000000000000400, 0x100001000000000000001004000040000000000010000100000000000000100401000010040000001000000000100000000010040000400004000040100001000010000000001004010000000001004010000100000000000000100000, 0x400000000040000400004010040000401000010040000000000000040000400004010040000000000000000000400004000040000400000000040100001000010040000000004000000000400000000000000401004000000000000000000040000000, 0x100001000010000100000004000040000400004010000000000000000000100001004000040000401000010040100001000000000100001000000000100400004010000100000000000000100000004010000100401000000000100000000010000000000, 0x400004000000000400004010000100400004010040000400004000000000000000000000000000004010040000400004000040000400004010000100001004000000000400000000040000000000000040100400000000000000000004000000000000, 0x1000000000000001000010040100000000010040100000000010000100001004000040000400004010000000001000000000100000004010000100401000000000000001000010000000000004000040100000000000000100001000000000000000, 0x4000040000400000000040100001000010040000400004000000000400004010040000401004000000000000004000040000000004010000100400000000000000000004000000000000004010040000000000000000000400000000000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 8) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (9*9) 37 Kernel9.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (9*9) (Kernel9.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 8, dilate (9*9) (Kernel9.masks j) = paddedMasks j) i
  rw [hm, show dilate (9*9) witness = 0x1000000000000400000000000100001000000040000400004000000000400004000000000000000010040000000000010040100401000000000100401000010000100001000010000100001004010040100400004010000100000004010040000001 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 37 ≤ worstCost 9 :=
  lower_of_packed_witness Kernel9.masks witness (fun q => (Kernel9.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 9) = 37 :=
  witnessCost_eq_of_packed Kernel9.masks witness (fun q => (Kernel9.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower9

end

section

/- Complete dual certificate for the quiet space of the 16 × 16 Lights Out board.
Mask index is column + 16 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel16

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0xd8380454d6ee1411e0d545040d5b5444dbb555410ed64150ed8e0105ee034401, 0xdc6c0a82c6ab222ab1c0a88a1c1b82aadab080221ac7a208addb0288ab07aa02, 0xed6141138ed4150dbb540553b601045038d1514363b5444e0d50551ed8e4504, 0xb1c08aa06b7002886dac82aaab072a20c0770a82dab0080ac6ab20a2b71ca208, 0x35b64401dbb54504363b045438ed5115e3580551ee0340550ed65444d8385010, 0xc07720a2b1c0aa021ac78828c6aba080776b028871b7a88adc6ca2086b702a20, 0xd5631514e0d544010ed65010d6ee4055363b010535b64504d83841503b601140, 0x776ba208c07782aa06dc8aa0dc6c80221c1baa02b71c28a8dab02a20b1c0a080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dualTable : Array ℕ := #[0x1540e360415000384104e3b61405d5bb0015d58e1440e36e404503834501ee00, 0x2020b770a208006ca28ab6b72208c1ab0020c1db22a0b76ba0a806c7a882ab00, 0x4260fe903e98a274893e7da931113612702e9e779d8c76253cf12d4e5d84e500, 0x82a01db0aaa8b71c2802db1b28a2b6aca8001aac8aa2c01baa826adc20881b00, 0x100e3805440356011500e380404003604450edb104536365104edb81110d600, 0x8020ab702808c76c020ac07722a8b6dba2a80077a20ab76c2008c7700a20dc00, 0x314b6a78bafff806cef6cc67fc6cb6e57c310cae6f948bd8b6100ae0ac40a800, 0x8a08c01caa226b6b222a1c00082a006b08a21ddc20286db0a020ddc0a8807000, 0x104400ee11013b6d4100d8ed4441360e05543b585510eee01140d5800500d800, 0xa2a2c1b780a0000780aac1aca288777000a076c0a080c7008a001c00a000ac00, 0x744a69fbfaba1b68dab619e9fc79635e6834ef182e908be0f740e980b9007e00, 0x8ac1ca2221b6b822adc00882a006b88a2dddc80281db0a820b1c02280c700, 0x335c5c52f98a2a1992b45497454e39f213a904cd9c896f029a0f8c05c803300, 0x886ddc8002addb2082dc1c2aa8b6b0aa201dc08280db0082001c00a800b000, 0x26128936f9daffac86e937f3450d5a7206aa52c9d884d706ca0cec058800b00, 0x20a001b022a077008021b77282077078aaaadac2a88c77000a0c6c02880ab00, 0xed58504435b61445035b10053b564054db804114383615550d63044103800100, 0xab6ca0021b6b800adb7080221b07a0a8aaab0a00b1ab802871c72a821b000a00, 0xee3640410ed55454d803505000db5150db83501403b55511d60e440438001000, 0x70008a00ab002280ddc02a20b6b0aaa81c1c8082dddb880201dc8a88db008a00, 0x363611410d5500140d63110036e35154edb51151d6ee0114d5581450e3804100, 0x701c022a7777a008c76b8a001c6ba088adb7008aac6ca2081b708220dc008800, 0xee001400d8001000e000400000004000e0001000d8001400ee00510035801500, 0xdc6c0882c1ab2aaaab00822a6c6b00a26ddc8028adb02020ddc02880b000a000, 0x38ee01453b835001e3800541eee341150d565044d5b844503b6014400d800500, 0xc6aca8a26b1b20021b1c00a81ab022206dc0a280db00a2006c0020001c000800, 0xd6e00450d8380004d8360445d6db1445e03644040e385150d56044403b801100, 0x777700227700a2a2c1b780a0000780aac1aca288777000a076c0a080c7008200, 0x3b504050db814113b834555d6d6554403b85050db60504003805500d6005400, 0x1dc808ac007a08071c70a2a6aac8088ab7028a0c6c00080c7002a00ac00a800, 0xe34554edb50551e0ee541436d8141000e0154035805100ee001400d8005000, 0x6b28886db7a88ac06c88081c70a2a0aac00880b7008a006c00080070002000, 0x537413266f8d9477992f739134543547713e9e9a9ddd76133ce12d405d80e500, 0x882207778200c077a2a276c002827007aa88dadba88877070a026c008800b000, 0x773a94d3802654aa578d87fb9c7d6d421d1a44e1f2492b1e9ae4c940a5807500, 0x2aa0c6b00228c1dc20a2b06ba82a1c00822adb6b82221c1ca808b0002000c000, 0x372a7aeb8562b7fc0698bf18983c5b42585b9f82b71c1d289ef0f140f5809500, 0x280aac1b8a2a777028021b770820070702aa01ac008800700020000000000000, 0x733b74d0d42362a4429d844d8c6c56cf5c5a9c0cb6481df09ea0f140f5809500, 0x808adddb880a01c08aaadb6b8aa201dc8828ddb080201dc0a880b0002000c000, 0x326aa18b803261c4129c5f2edc795599081e49b4f61828909be0c940a5807500, 0x8a006c0008007000a000c000800000008000c000a000700008006c008800b000, 0x1371c52b3e9999ccd82b9da43015d591246eab148cd8781038e02d405d80e500, 0xa22aac6b00a2addca0281db08820c1c0aa806b0022001c000800000000000000, 0x762b41689527b49212d88a96c829b6f9485e4a34b318c6909be02740f1804d00, 0x202ac07a0081c1b8a28c777a00a776c02087070aaa0dac0a88077002a001c00, 0x335c5c52f98a2a1992b45497454e39f213a904cd9c896f029a0f8c01c80d300, 0x2826dc78228aaab2880c76b0288c1b7208ab06ca8081c7082a0dac00080db00, 0x360e4415d83b404538d615540d800514003605550d6314413b804500d6005400, 0x700208076c080a0b7700288b1ac88aa6c070aa076b7aa22ddc0a2806b002a00, 0x3b8e15550edb01550d8e1100360e5015ee3b1545db561514eee0514035801500, 0x1ab0a288ac6c000aac77a2a81adb80a8db77808a1aaca228adc00280ab00aa00, 0x3b6010100350144035b05040ed51111356e5414e3580050e380550036001400, 0x1c07a00aac1c0220ab6caa22001baa02ab1c02a8adb0a2a01b008200dc008800, 0x35bb11100e030414003504510eee101436d85010eee01440d8001000e0004000, 0x1db700021db0280a71ab8222b6dc0228b1b088206dc008807000a000c0008000, 0xe11153bbb4005dbb64104383815500d600440038001000000000000000000, 0x6db7a002ddb0a80a71ab022276dca228c1b0802001c08280c700aa006c002800, 0xedbb0110ee03441400354451eeee0014eed8441000e04540ed800100ee004400, 0xb007280adc1c2220ab6c8a22701b2202071c28a86ab0a220ddc0a2806b002a00, 0xd5b6450138351144035b150436d55511e36e0114e0d8501038e015400d800500, 0x76c0a820dab0aaa8701c028276dba282c01c82a806b08a20ddc0a2806b002a00, 0x3564151e00d1140db6d1141e00e415403584510eee00140ed800100ee004400, 0x1dc808ac007a08071c70a2a6aac8088ab7028a0c6c00080c700aa006c002800, 0x627a77b3c17654921689644d8878b8f91d0f916fe609c870daa0cac0e0809b00, 0x82a276b7222001c7208a701c88a0adac2882c06b080adc7002a0dac00080db00, 0x5104038e5451d555410436db010435554451db8e45043600040038005000e000, 0x828706ca0aac1c7820006c78a2addac82081ab0a080ab7008a0b6c088806b00, 0x322b79688527b49202d8b2968c2960f91d5e49b4e3581df0cba024c0b480a300, 0x2001c00280070008000b0000800ac00aa000700a080b6c02080c7000a00dc00, 0x4730c5c86b8c4c9a986fa81c3445eef1702e469498d8a3902de0c3400980dd00, 0xa888dddca0026ddb20821c1c0aa806b0022001c0008000000000000000000000, 0x4264109e7b89a1c1c92a9e2a2441e0c9757e45f49998a3902de0c3400980dd00, 0xa02dc070008dc1b0a28c777200ab76ca2080070a2a0b6c02080c7000a00dc00, 0x237a4c33d13657f202d951f5d83c55af0c1a478ce7481df0cba024c0b480a300, 0x2a20c0700a88daac082ac6c72000b6c7a02a06aca888ab7008a0b6c088806b00, 0x655a8443abbe2d5ecaf31732f83c63686c30e1203fc0be80b3003200fc004800, 0xa2220077a280b6b72202c1b0000ac1ab2222b6dca22801b08020c1c0a2807700, 0x777fac3ed522b9c9439d5ca0882d80c1490e7f54f7581d109ee0f140f5809500, 0x8ac1ca2221b6b822adc00882a006b88a2dddc80281db0282071c08280b700, 0xd6d645113b6d15100ed501050d58104135bb5451e3600040e380550036001400, 0xb6dc220ac1c700a0c0772002b070a8aa1ddb802addb0882001c08a80db008a00, 0xe0001000d8001400ee0051003580154000e0141036d85410e0e00540ed804500, 0x71b7a802ddb0a00a6dab20221ddc08a8007008001c7022a06ac0a880c7008200, 0x3bb514050db804110383015500d6004400380010000000000000000000000000, 0x6b1c00aa6ab78a28b1db00a8b077880a6c6c0a8876b0aa20ddc0a2806b002a00, 0xd8031504ed8d555538d8005138035455eed61044d6380150d5601440e3804100, 0xb06b0888adb7a88a006ca808ac700aa0b6c08a806c0008007000a000c0008000, 0xe0e00050e03850043836044536db4445d8364004383815500d60044003800100, 0x6ab20a877078222b0700a8aaaaba0221adc8228ddb0882001c08a80db008a00, 0xeee3515435b5155100ee141436d85410e0e00540ed8041000e005400d8005000, 0xdc07200aac1c82206b6c0a22701ba202c71c88a81ab0a220adc00280ab00aa00, 0x38ee01453b835001e3800541eee341150d565044d5b8545003605040db805100, 0xc6c7802a06ac8888db7088a006c08080c700aa006c0008007000a000c0008000, 0xd6034104358d055538d85051e0030055e0d651443bb84050db6040403b801100, 0x76ab80a8b7070222b0708a8a6aab00226adc8a28b1b0802071c02a801b000a00, 0x27010a83bdc4122d82b454a35500012356f4514d8d8401038e015400d800500, 0x2a801ac008a00770028001b0008000700020000000000000000000000000000, 0x766f9986902661ff02d867fb99288017591a47b4b218c8908fe01f40a180ad00, 0xa22adc6ba8a271dc022876b0a2a0c00082a006b08a20ddc082801b00a200ac00, 0x1335c5c53f989aa1dd2b93492154e01f717a4b2c898895707ca02ec018800b00, 0x8aaa1daba282ab6c0a80b1ac80a2701b28821ddc00281db0282071c08280b700, 0x4444d8ee41013b6d110000ed1041380e4454d6d8541000e05540d58041003600, 0x2000c0000000c0002000b000a8001c008200db0082001c00a800b0002000c000, 0x144438ee4101db6d410038ed14410e0e01540d58111036e05140ed801100d600, 0x2aaadaba2821b6c8280ddac8aa2071b8002c71ca8a86ab022201dc00a800700, 0x17351dc53f9842a1d92b45493454039f313a484cc9c876f069a0f8c01c80d300, 0x202ab06ba8a21ddc8028ddb0882001c08a80db0082001c00a800b0002000c000, 0x477425263a8d77f7996f90f1600400ff617a93cc8cc840f06da0c0c04c803300, 0x8a08c01caa226b6b222a1c00082a006b08a21ddc00281db0282071c08280b700, 0x1110edb85104363610450edb0445003604040e385150d56044403b8015000e00, 0xa0a06db020a81c1c0a8206db0282001c02a806b08a20ddc082801b00a200ac00, 0xd60e5415003b5445d6d644543800105400d611443bb84050db6040403b801100, 0xc06baa886ab7200a1aac02a81c0028a871ac8288b77000a0b6c0808077002200, 0x36ed5441e00e0454eed840500e005550db5855100ee04140ed800100ee004400, 0xb6c7282adaac2a88b070a2200700a8a0aab00220adc0a2801b008200dc008800, 0x100038004400d600550003805040db60504003805500d600440038001000, 0xb6c7002ab6ac8088777022a001c0200071c08a80ab002200dc002800b000a000, 0x36ed10410e0e05540358011000e0004000000000000000000000000000000000, 0xc06b2888adb7888a706c2008007020a071c08a80ab002200dc002800b000a000, 0xd60e551503bb5005dbb6510400385150db60504003805500d600440038001000, 0x770a828ab1c0082aadbaa82001caaa8aab00220adc0a2801b008200dc008800, 0xdb565151000d5140db6d5141000e5154db5855100ee04140ed800100ee004400, 0xac6ca88201abaaaaab00022aac6ba0a21ddc8028ddb0882001c08a80db008a00, 0xd5b85414038e5141d8ed54000eed4041ee0e1554db581510eee0514035801500, 0x1aab88a8c707a22270700a8a6aab8022aadc0a28b1b0802071c02a801b000a00, 0xedbb0110ee03441400354451eeee0014eed80410e0e05540358011000e000400, 0xc71b00a0c6ab2808aab7828a6c6c00086c7002a06ac08880b7000a00ac00a800, 0x1415ee355150356d145103b6115038ee4414d6d8541000e05540d58041003600, 0x2220ab708a08706c228a06b72a086dabaa22c6dc822801b08020c1c0a2807700, 0x362e4f65c0336f2946dc87238c28554f595a920ca6482bf0cfa01cc0e4804300, 0x2200b000aa001b008a80c1c0a8206db0282001c02a806b00a200dc00a8007000, 0x1335fdc56b9874a1cc2b46c9241438ff717a93cc8cc840f06da0c0c04c803300, 0xa801dc022206ab0a8a8c71c8202001b8202c71ca8a86ab022201dc00a800700, 0x405e00d5414363b15440355111138ee4414d6d8541000e05540d58041003600, 0x88addca0021ddb8882c01ca8a86db0282001c02a806b00a200dc00a8007000, 0x551ed5b441103604001e3631415d5560044d5b81450e360404003804500ee00, 0x88201c70a281aab2880776b8a88adb7288ac06c0808dc7002a0dac00080db00, 0x677f4c3e9522b9c9039dbca0982d58c1590e9f54b7581d109ee0f140f5809500, 0x82a81dacaa8ab77728a8dadb2aa8b077aa0a1b6c8a08c070aaa06ac020801b00, 0x240b5118ffaf2e3e9af2cc51a829603e28740c983b905de0f3403180b900a600, 0xa8a01db080a8dc1c8a8206db8282c01c82a806b08a20ddc082801b00a200ac00, 0x211b64a0beabf808cab7c28aec6c80086c7002a06ac08880b7000a00ac00a800, 0x8a006c0008007000a000c0008000000000000000000000000000000000000000, 0xe03b1150db631144e00d415503584510eee00140ed8041000e005400d8005000, 0xc070a0a871dc0a226aab808aab7028a0c6c00080c7002a00ac00880070002000, 0xe3005400350011000e00040000000000000000000000000000000000000000, 0xb1dc2a8adb072a00b007a20a071ca8a8aab00220adc0a2801b008200dc008800, 0x3bb54005dbb84111380315150db60504003805500d6014403b804500d6005400, 0xab770022ab00a8a206b7a020b6c7202ac6ac0888db7008a0c6c02080b700a200, 0x38e04050d8384404363605453b5b5545ee361004d6380150d5601440e3804100, 0xc1b788021db0a00aadab0022addca0281db08820c1c0aa806b0022001c000800, 0xdb551455ed8054153bb50510360d4501db8e44543558011036e04140d5805500, 0x6ddc088a7007a080c1c7822a06ac8888db7088a006c08080c700aa006c002800, 0x36030104358d4555d8d840513803105500d611443bb84050db6040403b801100, 0x6db0a808c1ac8a2a1ac7a800b6c7202ac6ac0888db7008a0c6c02080b700a200, 0xdbbb0510d6031414e03544510eee4014eed80410e0e05540358011000e000400, 0xb71ba0a006aba808aab7028aac6c80086c7002a06ac08880b7000a00ac00a800, 0xee001400d8001000e00040000000000000000000000000000000000000000000, 0x6c0008007000a000c00080000000000000000000000000000000000000000000, 0x345e5fcdfbef2e0b9ef7c269b979555e6c34d7187e906be0f7400980e9004600, 0x2881adc20826b1ba822c76c8222001b8202c71ca8a86ab022201dc00a800700, 0x4761c5136add4f1a9c7ea5a72040d547352a90accc88a37078a016c04880eb00, 0xa88adadbaa8a7000028a76dba282c01c82a806b08a20ddc082801b00a200ac00, 0x322b9768c027b712429851f69869b5791d5e9c34f718fe908be02740f1804d00, 0xa2a21db78aa0c707a02a776c02087070aaa0dac0a88077000a006c008800b000, 0x5625287d3a9c7a97886ea6123111eda9713e46749898a3902de0c3400980dd00, 0x228a71db880aadc028aac06b08a2dddc0028ddb00820c1c02a80ab0082006c00, 0x726f7986c42657ff17d8647b8868b8f71d0a916ce608c870daa0cac0e0809b00, 0x88081c1ca222ab6b0a2ab000802a706b28a21ddc00281db0282071c08280b700, 0x5110edb81104d6360045d6db1445e03644040e385150d56044403b8015000e00, 0x2a0b1b088a86c1c0a8276dba282c01c82a806b08a20ddc082801b00a200ac00, 0x251b5ca0eeab1808cab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x2a00ac0088007000200000000000000000000000000000000000000000000000, 0x1400d8001000e000400000000000000000000000000000000000000000000000, 0x8007000a000c000800000000000000000000000000000000000000000000000, 0xd6ed5441000e5454d6d844513803105500d611443bb84050db6040403b801100, 0xb1c720aac06c0028c000202ab06ba8a21ddc8028ddb0882001c08a80db008a00, 0xed800540e0e0541036d8141000e0154035805100ee001400d8001000e0004000, 0x6c1ca22adb77a2086c6b20881db7088a006c08081c7022a06ac0a880c7008200, 0x3b610013bb54104d83b454435550011356e4514d8d8401038e015400d800500, 0x6ddba280db1ba2206c6b20881db7088a006c08081c7022a06ac0a880c7008200, 0xeeed0441e00e545436d8141000e0154035805100ee001400d8001000e0004000, 0xc777a8226b0020a21ab702a01c0728aa71ac8288b77000a0b6c0808077002200, 0x3b80014038e05410eed100036ed5041ee0e1554db581510eee0514035801500, 0xc6ab80a807078a22dc70828a1aaba022aadc0a28b1b0802071c02a801b000a00, 0xedbb41100e035414d83554510eee4014eed80410e0e05540358011000e000400, 0x1b1ba8a0b6ab2808dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0xd600440038001000000000000000000000000000000000000000000000000000, 0xac00880070002000000000000000000000000000000000000000000000000000, 0xd8001000e0004000000000000000000000000000000000000000000000000000, 0x7000a000c0008000000000000000000000000000000000000000000000000000, 0x53742b263b8d7a77882ea6123111eda9713e46749898a3902de0c3400980dd00, 0x88226b7700006b778820b7070aaaadacaa880770a0a0b6c02080c7000a00dc00, 0x773a42d39126b92a06c9b1158d7c602f1d1a498ce3481df0cba024c0b480a300, 0x2aa06db0aaa8c71c800a07078a80ddc7822a1aaca088ab7008a0b6c088806b00, 0x305a87c3fbfef63e9ab314b2ad3cb5682830d9202fc0be80b3003200fc004800, 0x2222ab778a007077228206b02a0a6dabaa22c6dc822801b08020c1c0a2807700, 0x1264269e6a89ac41c82a902a3041d8c9357e9df4dd98959029e0fb4059803d00, 0x8a8ddac008adc770aa8c6db22a8b077aa0a1b6c8a08c070aaa06ac020801b00, 0x700b5118abaff83edef2f451b829603e28740c983b905de0f3403180b900a600, 0xa0a0ddb0a8a8701c028276dba282c01c82a806b08a20ddc082801b00a200ac00, 0x611b84a0aeab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x22001c0008000000000000000000000000000000000000000000000000000000, 0x4400380010000000000000000000000000000000000000000000000000000000, 0x8800700020000000000000000000000000000000000000000000000000000000, 0x1000e00040000000000000000000000000000000000000000000000000000000, 0xa000c00080000000000000000000000000000000000000000000000000000000, 0xdbb14103b834555d6d6554403b85050db60504003805500d600440038001000, 0x1dab22286ac7a800c6c7802a06ac8888db7088a006c08080c700aa006c002800, 0x38384154db6e4155383b15050db60504003805500d6014403b804500d6005400, 0x1dc0a8a1b072a08701b8228b777000ab76c820870702aa01ac0088007000200, 0x3b6e5105e0e30041e000504138e3051535564044d5b8545003605040db805100, 0x6dc7a8aac06c88081c70a2a0aac00880b7008a006c0008007000a000c0008000, 0xd6035404000d5455d6d844513803105500d611443bb84050db6040403b801100, 0xadb00208aaaca82a06c7a000b6c7202ac6ac0888db7008a0c6c02080b700a200, 0xdbbb511000035014d83554510eee4014eed80410e0e05540358011000e000400, 0x771b88a0aaab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0xe00040000000000000000000000000000000000000000000000000000000000, 0x1c00080000000000000000000000000000000000000000000000000000000000, 0x3800100000000000000000000000000000000000000000000000000000000000, 0x7000200000000000000000000000000000000000000000000000000000000000, 0xe000400000000000000000000000000000000000000000000000000000000000, 0xc000800000000000000000000000000000000000000000000000000000000000, 0x43641d1e6ac89722983f737c34053571712e9e949dd876103ce02d405d80e500, 0xa00a1c1b8a28c777a00a776c02087070aaa0dac0a88077000a006c008800b000, 0x53752b253b8c7a77882ea6123111eda9713e46749898a3902de0c3400980dd00, 0x282a776b8a2aac00282ac06b08a2dddc0028ddb00820c1c02a80ab0082006c00, 0x672f74e6c066547f16d8647b8868b8f71d0a916ce608c870daa0cac0e0809b00, 0xa28806dcaaa2ac6b082ab000802a706b28a21ddc00281db0282071c08280b700, 0x410d8380004d8360445d6db1445e03644040e385150d56044403b8015000e00, 0xa8a0dab0aaa8701c028276dba282c01c82a806b08a20ddc082801b00a200ac00, 0x711b8aa0aaab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x200000000000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000, 0xeed51514db631500eee3515435b5155100ee141436d85410e0e00540ed804500, 0xadb0080ab1ab822276dc222801b0202071c08a80ab002200dc002800b000a000, 0xe36d0105e0e0505538350410360d4501db8e44543558011036e04140d5805500, 0x1dac222a6ac7a800c6c7802a06ac8888db7088a006c08080c700aa006c002800, 0xd6e35444000d5455d6d844513803105500d611443bb84050db6040403b801100, 0xac700288aaaca82a06c7a000b6c7202ac6ac0888db7008a0c6c02080b700a200, 0xd83b501000035014d83554510eee4014eed80410e0e05540358011000e000400, 0x701b8aa0aaab2008dab7228aac6c80086c7002a06ac08880b7000a00ac00a800, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 8) : Cell 16 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 16 (k / 16), Fin.ofNat 16 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 8) : ℕ := masksTable[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 16) : ℕ := dualTable[cellId c]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 8) : Quiet (generator (n := 16) masks j) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ t : Fin 8, ∀ c : Cell 16,
    ∑ x ∈ neighbors c, generator masks t x = 0) j c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct : ∀ c : Cell 16, xorFold (neighbors c) dual = targetColumn anchors masks c := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 16) :
    Quiet q ↔ ∃ x : Fin 8 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel16

end

section

namespace LightsOutBridge.Lower16

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x2000000001200326cc660f99dc993edbffbfffffebffdffffffff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0x20007000212000d6c9be2e261799a2a5e727263bf3bff9ff83ffc8001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 16).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 16,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x40100001004000000000000004010040000000000000000000001000000000100001000010000000401000010000100400004010040000401004000000000001000010000000000000010000000001004010040000000000000040100001000010000100001000000000100001000000000000001000000000000000004010000100001000010040000401000010000100001000000000100000000010000000401000010040000401004000040100001000010000100001000010000100001000000000000001000000000000401004000040100001000010040000001000000000000001000010000100000000000040100400004010000100400000000040100400000000000000000000010000000000000010000100401004000040100400000000000000000004010000100000000010000000000000000000000001, 0x40100001004010000000001004000040100000000000000000400004000040000000000000040000401000000000100400004000040000400004010000000400000000040000000004000040000400004000040100000000010040100000000000000000400004000040000000004000000000400004000000000001004010000000000000010040000401004000000000000004000040000400004000040000401000010040000400004000040100000000000040000000000000000000000004000000000400000000000100400004000040100000000010040100400004000000000400000000000000400000000040000400004010000100401000010040000401000000000000000004000040000000004000000000400004000040000401000000000000001004010040000400004000040000000000000000000400, 0x4010040000401000010000100400000000000100001000000000000001000000000100000004010040000000004010040000401000010000100000000000000100001000010000000000004010000100400004010040000401000010000100001000000000000000000010000100001000010000000401004000040100001004000000000000000000000100000000000000100000000010000100000000000000000401004000000000401000010000000001000010000100000000010000100000000000040100001004000000000401004000040100001000010000100000000010000000001000000040100400000000000000401000010000100001000000000000001000010000100001000000000100401004000040100001004000000000401004000000100000000010000100000000000000100000, 0x40000401000000000100401000000000000000004000000000400004000040000400000000000000001004000040000401000010040100000000000000000000000000040000400000000040000000000010040000401000010040000400004010000000400000000000000400004000040000400004000040000400004000040100000000000000100401000000040000400004000000000400000000000000401000000000000000000010040100001004010000000000004000040000400000000000000400004010000100400004000040000401000000000000000000000040000000000000000000400004000040100000000010040000400004000040000401000000040000000000000040000400000000040000400004010000100401000000000100401000000040000400000000040000000000000040000000, 0x401000010000100400004010000100400000010000000001000000000000000000000000100401000010040000401004000040100001000010000100000000010000100000000000000100000000000040100001004000000000401004000040100000000000000100000000010000100001000000000000401004000000000401004000040100001000010000100000000010000000001000010000100401004000000000401000010000100400000000000000000000010000100001000010000000001004010040000401004000000000000000000040100001000000000000000000010000100001000010000000000004010040000401000010000100400000010000100001000000000100000000010000000401000010040000000000000040100400000000000100001000000000000000000010000000000, 0x40100000000000000000001004010000100401000000040000000000000040000400000000040000400004010000000001004010000000000000000040000400004000040000000000000000000400000000000100400004000040100000000010040100400000000040000000000000040000400000000040100000000010040000400004000040000401004000040000000000000040000000000000000000001004010000100401000010040000400004010000000000000000040000400000000040000000000010040100000000010040000401000010040100400004000040000000004000000000400004000040100001004010000000001004000040100000004000040000000004000000000000004000000000001004000040000401000010040100000000000000000400004000040000000004000000000000, 0x40100001000010000100001004000000000401000000000100001000010000000001000010000000401004000000000000004010000100001000010000100000000010000000000000000000000001000000000000401004000040100001000010040000001000010000000000000000000100000000000040100001000010040000401004000040100400000010000000000000000000100001000010000100000004010000100400000000040100400004010000000000000000000100000000000000100001000000040100001000010040000401000010040000001000000000100001000000000000001000000040100001004000000000000004010040000000000010000000000000010000100001000000000000000004010040000401000010040000000000000000000001000000000100001000000000000000, 0x100401000010040100001004000040000401004000040000000004000000000000004000000000401000000000000000000010040100001004010040000000000000040000400004000040000400000000000000001004000040100001004010000000400000000040000400004000040000000000000040100001004010000000001004000040100000004000000000000000000000000400000000040000000000010040100000000000000100400004010040000400004000040000000000000000000400004000040100001004010000000001004010000000000004000040000000004000040000400000000040100001004000040000400004010000000000000000040000400004000000000400000000000000400004010000000001004010000000000000000040000400000000000000400000000000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 8) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (16*16) 124 Kernel16.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (16*16) (Kernel16.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 8, dilate (16*16) (Kernel16.masks j) = paddedMasks j) i
  rw [hm, show dilate (16*16) witness = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000400000000000000000000000000000401000000040000001004000040100000004010000000001004000000100400000000000000401004010040000001004000000100401000010040100000004000000100400000010000000401004010040000401000010040000401004010040100401004010040000401004010040100401004010040100401004010040100401004010040100400004000040100401004010040100401004010000100401004010040100401004010040100401004010040100401004010040100401004010040100401 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 124 ≤ worstCost 16 :=
  lower_of_packed_witness Kernel16.masks witness (fun q => (Kernel16.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 16) = 124 :=
  witnessCost_eq_of_packed Kernel16.masks witness (fun q => (Kernel16.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower16

end

section

namespace LightsOutBridge

open OMA.S_oeis_a353071

/- Complete a packed row-space certificate from its first row. The recovered
table is checked independently against all finite-grid equations. -/
def chaseMasks {n : ℕ} (target : Cell n → ℕ) (seed : Array ℕ) : Array (Array ℕ) :=
  (List.range (n-1)).foldl (fun rows r =>
    let current := rows[r]!
    let prev : Array ℕ := if r = 0 then #[] else rows[r-1]!
    let next := Array.ofFn fun j : Fin n =>
      let above := prev.getD j.val 0
      let west := if j.val = 0 then 0 else current[j.val-1]!
      let east := current.getD (j.val+1) 0
      let goal := if hr : r < n then target (⟨r,hr⟩,j) else 0
      goal ^^^ above ^^^ current[j.val]! ^^^ west ^^^ east
    rows.push next) #[seed]

end LightsOutBridge

end

section

namespace LightsOutBridge

open OMA.S_oeis_a353071

/- Four singleton or empty sets for the valid directed neighbors. -/
def shiftedCell {n : ℕ} (a b : ℤ) : Finset (Cell n) :=
  if ha : 0 ≤ a ∧ a < n then if hb : 0 ≤ b ∧ b < n then
    {(⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)} else ∅ else ∅

theorem mem_shiftedCell {n : ℕ} (a b : ℤ) (j : Cell n) :
    j ∈ shiftedCell a b ↔ (j.1.val : ℤ) = a ∧ (j.2.val : ℤ) = b := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := j
  simp only [shiftedCell]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/- A cheap evaluator, with out-of-bounds sites equal to zero. -/
def padded {n : ℕ} (b : Cell n → ℕ) (r s : ℤ) : ℕ :=
  if hr : 0 ≤ r ∧ r < n then if hs : 0 ≤ s ∧ s < n then
    b (⟨r.toNat, by omega⟩, ⟨s.toNat, by omega⟩) else 0 else 0

theorem xor_shifted {n : ℕ} (b : Cell n → ℕ) (a d : ℤ) :
    xorFold (shiftedCell a d) b = padded b a d := by
  unfold shiftedCell padded
  split_ifs <;> simp [xorFold]

def fastXor {n : ℕ} (b : Cell n → ℕ) (c : Cell n) : ℕ :=
  let r : ℤ := c.1.val
  let s : ℤ := c.2.val
  b c ^^^ padded b (r-1) s ^^^ padded b (r+1) s ^^^ padded b r (s-1) ^^^ padded b r (s+1)

theorem fold_union_xor {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t) (b : ι → ℕ) :
    xorFold (s ∪ t) b = xorFold s b ^^^ xorFold t b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit : bitAt (xorFold (s ∪ t) b) i = bitAt (xorFold s b ^^^ xorFold t b) i := by
    simp only [bitAt_xor, bitAt_fold, Finset.sum_union h]
  have hinj : ∀ x y : Bool, (if x then (1 : ZMod 2) else 0) = (if y then 1 else 0) → x = y := by decide
  exact hinj _ _ hbit

theorem xor_neighbors_fast {n : ℕ} (b : Cell n → ℕ) (c : Cell n) :
    xorFold (neighbors c) b = fastXor b c := by
  let r : ℤ := c.1.val
  let s : ℤ := c.2.val
  have sets : neighbors c = {c} ∪ shiftedCell (r-1) s ∪ shiftedCell (r+1) s ∪
      shiftedCell r (s-1) ∪ shiftedCell r (s+1) := by
    ext x
    simp only [mem_neighbors, Finset.mem_union, Finset.mem_singleton, mem_shiftedCell,
      Prod.ext_iff, Fin.ext_iff, Nat.dist, r, s]
    omega
  rw [sets]
  repeat' rw [fold_union_xor]
  · simp only [xor_shifted]
    simp [fastXor, xorFold, r, s]
  all_goals
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_singleton, mem_shiftedCell, Prod.ext_iff, Fin.ext_iff,
      r,s] at hx hy
    omega

theorem quiet_of_fast {n : ℕ} (m : ℕ)
    (h : ∀ c : Cell n, fastXor (fun x => (m.testBit (cellId x)).toNat) c = 0) :
    Quiet (maskBoard (n := n) m) := by
  funext c
  rw [mulVec_apply_neighbors]
  have hh := congrArg (fun b => bitAt b 0) (h c)
  rw [← xor_neighbors_fast, bitAt_fold] at hh
  change ∑ x ∈ neighbors c, bitAt m (cellId x) = 0
  convert! hh using 1
  · apply Finset.sum_congr rfl
    intro x _
    simp only [bitAt]
    cases m.testBit (cellId x) <;> decide

end LightsOutBridge

end

section

/- Complete dual certificate for the quiet space of the 29 × 29 Lights Out board.
Mask index is column + 29 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel29

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masksTable : Array ℕ := #[0x455104576adc76c1041412c6c6ac61004010adb6aadd401554006c00075415554aaaaaaa80500006ac6aaad5005550071c00751545516c6c6ac65145051dc076dc11544116aaaaaab100451076adc76945141446c6c06c1004010071c0070154001406c00060140001, 0xa80a8a8d60d6d6228a2228eeee0ee280a0280db600d820200200ee000e02200020000000008800080ee000e08080080db600d8a0280a0eeee0ee8a2888ad60d6d62a02a2a00000000a80a8a8d60d6d6228a2228eeee0ee280a0280db600d820200200ee000e0220002, 0x14141541b1b1ab1955541576c6db6c5415054b001ab0510455101c7001d5145551aaaaaaa81040012b6daab744115441aab01ac05014076c6db6d00005001b1b01b50505506aaaaaaa1414014b1b1ab1c0001401c6c71c654150541aab01a845100441c7001c0410004, 0x8a2888aedb6eed828a002b8003b80aa2a8aa35b583588888088383803808080080000000020200203838038222202235b5835aa8aa2ab8003b800a2800aedb6eeda28a222800000008a2888aedb6eed828a002b8003b80aa2a8aa35b58358888808838380380808008, 0x10040101c0701c11044111ac6b1ad5555555c1b06c1c4511444701c0714551545aaaaaaa84010042dab6adb11445116b1ac6b00000001ac6b1ad1144511b6adab684010042aaaaaab45515451c0701c4451144706c1b0755555556b1ac6b11044110701c0701004010, 0xa2228a2dbbb6dba800a2800ee000eaa2a8aad60d6d622022220e00e0e02002020000000008008080e00e0e08808888d60d6d62a8aa2a80ee000ea0028a0dbbb6dba888a2880000000a2228a2dbbb6dba800a2800ee000eaa2a8aad60d6d622022220e00e0e02002020, 0x10550505c6ac6c6d5055551b6db1b6541505406ac00691544115c0071c11554515aaaaaaa900041036aadb6a4551045ac06aac40501405b6db1b601400016c06c6c41541416aaaaaaa5005050c6ac6c6805000071c71b1c5415054ac06aac44011441c0071c04001040, 0x2a2a02a35b5835a888a28bb83bbb8280a028d8036d8080080838003b8080008800000000200022038003b802002020d8036d80a0280a3b83bbb8a2228a235b58358a8a80a800000002a2a02a35b5835a888a28bb83bbb8280a028d8036d8080080838003b808000880, 0x14411544b71dab7105041071ab1b1a1004010daab6da855500570001b005555055aaaaaaac0001401aaab1aa15540157001c70515455171ab1b1b14145141db701dd1045512aaaaaaa1144011b71dab745051451b01b1b010040107001c70500055030001b010000500, 0xeed6383a208aa2603b5bb60aa0a0a0db5b608aaa28aee38db560000a0038e3b55aaaaaaadb6db800aaaa0abb8e36d52000820563838d60aa0a0ad5b83b808a2008bbb58e0eaaaaaabbb836d6a208aa2356e0ee0a00a0a00db5b6020008203b6d8e020000a016db6e00]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed : Array ℕ := #[0xdb555b5a2aaa02ed800ee288aa222d8d580320a0a8a8eedb6d82082a2803558000a0a88a0d580ed8a20a82aeeed5838aa2028d6e0d560a800a2b8d838ed022282a60db80ec8080009638e035aa8a8208d8ee35a2888aa180d558eaaa8882b563b80c820a8023603800, 0x1db001b014001046dc01ab05501555ddc1c0751110501aadb6dc51441440701c0011105511c1c1add1510441aaac1c7501504506b1c0710401141ddc6dac055444171dac1ad414001476db07000504511ddab71d4555011c1c01db00055447076ac1d45104047706c00, 0x1e481d04cf214c76259cd4782b0bab2a23fc41516d3dd050f1d292901ba3e3fd7d8a0bcf262032e8e90081a0f402abb17015202441056fab192000557edbec6fa8020166d6c3032a80a47ee3bd3528082730d80c9b022286c80db56720088d658383b12a2809063b800, 0x6ac1db000514041addc6b11100455b6b76c744011001aac071c05141546c6b06c40014146b1b700145044501aaab6c401451576b1c01c0404441ddc0777455140101ddadc10104055c6b1b1b14040456aab6b000550555ac01c6b1055411776ac0715104010706c000, 0x18ee00362228020d80e0356a8082a836363838aa2a0860d6d6eea20a000d8d6dbb2a0a80803b8d60c80828a8ee0035582a0800d8d8ed5822a80a15835b8eaa880828363600e8a80a0360ed5802a008a0edbbbb8ca88aa2b6003b56a2202a203b8d8e2a02882156d5800, 0x1b071dc7551545506c6c1b11514051c1c000014150146b6ac1b01005155b1addc701110006db6b71c0440155b1aac6c04051146b6c6c005000551c1b1dac450554506aadddd5145151b71dadb55055540701c1dd0000415dc0776c050500471c71dc1414144076adc00, 0x526fe52ed03eefb4591b718232babf2c3249179ed156506c488b23a3bb53b2bab8209c7ab763fb381888980cf611ee9d2bf02c72cb38d23b3aa2e6345b8e44f8a296f6bb56123aaa1c473b8dd3d8200ffded63ab3000a8b93b55867282886338e3813a0a080656e000, 0x1b71b6c0141001076dadac15050150770771c05511011b6c006d1554445b71b76c44050101ac01c7001155146adadc745445106c01dadd050554476c1c001150051001c76dc4415140776b00740010556ddb06b10400510706c770154145006aaab00105050006c6c00, 0x183803bb80a02880038380e002202980db635a0888a8b8d835b82a000a8d6e0db882a882056eed5608882a09b5580d62082a0ad5b55b8e2220882ed6d80028080208d55638c2a88a2a003b5560a8a0220d6356e0a28a8a0eee03608a8a82056d56e00aa822018e36000, 0x71db06b550044476b6b6dc5005115b6dc06c140440476b071c1545454071aaac000004401c6adc015451401dac6c0014004006db1c0005054001daac00055440001c1c000004400007700000505000071ac00001050001dadc0004511000006ac0011015001ddb1c00, 0x13c8f0514fab46db4b7f54702b230091987113d9ed9d88501f0410ba1303d89e252801ef2b9631be218a2b2377572831701daac4948b5b23b9a8968d93b84e6d82820f66d82b2ba081c490380fb52a80490b580011888013903800efa08006dd80003baa20013e3b800, 0x1c0006b0000044070006dc5400514770076c44404446ab06ac145454001c771b04400004701dc6b05145455adc1ac704004006c701b1c0540055b7706ac00444446dab6dc00051141b6c06c000040406db71c000005401b6dac0000004006db6c0000000001b6db000, 0x10a8f0b24fab4c7b937fb9380b2ba24418a7f973e737e868ffe638923300b5c59d8201ef8e15675da928a9a0fa34a6e1d017aaaa4cb0ef2b99a0add81db64ec72824d7500e2b230aa07270d60fb58a2024beee001180a008fdb600efa0200006ee003baa200088e0000, 0x6db1dc55005456b76ac1d1504400771dc07141540506ddc0701010040076b06c0100451001ab76c051504406b01ac0501500076daab044041446ab1b1b544400171db6c700510151c1b1ab050411101c1db70010445006c01b0045101006ddc700110150006b6b000, 0x10454be4cf2bcef5a61f5a520381a291adc72b51e53f66bd9f3e10ba390063fd738081472616e40b69a2a10af40c9e0158372aa72130d781938203dba60dcc6d280962e6e3aba988a911cb55873fa088128b5b80392a28061d8d8047080806d38380112828006b83800, 0x6dab6c414140170071dac4550415b6b0070111015170701b1d01015100001c1b40410547071b6dc4454155b6adc1c1145540701ddb710451514071ac07444544076b0071c1555455c06aaac55100441ac6adc045051401ddc6c0050404001b01c00045140001adc00, 0x16ed838322822a260d5bbb402a820b8000d6020aa80ad8d55556aa00a8036d58358a8a082e0d8eee2a202022d8e03832a28aaa838edb588202a88edb83b8808a8285b836d80080a08160003808a02a80358358000a28800dbbb8008202800556d8000a0080018db8000, 0x6c06dab150401401c6b71c415410476b1c0040105416db01b1d000055076c006b101011001ac1c6c51511006b1dadb500054076c7006c4155541aab6aab05150046c776adc0144515b06ac6c04140046b01b1c05440541c776ac0400044001dddc011445401dc01c00, 0x16e00d83a0008220380d5b6aa0aa8b5b8e0000a282a2db55b5b62a00888d8d63830808880383b600e82a2a0983b6d8d8228aaa835b63622aa20a3b836003808802a8ee3835aa08a2896363bb82228028636eed802882081bb583800202a806d55580002a0801b60d800, 0x70706c0505441070776ac40441546c6ac00515415576b1aaac4101005ab076ac04054506dc76c701545015adab707154554071dc771d014045406c1aac444104476c1adc01015141c71c6c051500401c6b1c0011054006c6ac0045044006dddc00110540006b1c000, 0x1e90fde7450bc6d0c8f23918a98b091f4e4aab59cd1785e61f32b0ba33b5351da50203cd05756ae569a8a1aa2c372809783f0af2af3ed72b39221bed700dc4c7080f8208e3ab0928a8a47d55873780887f055b80398a281d738d804708080008038011222801ddbb800, 0x1ab1dddb40144401adc006c10011407771dab55150447706b1dc4010455ac06b1c01005406ac1c7705514015c1dc1c7440015007771ddd4115105ac06ab041411051ab076ac114144477706dc5544114776b06c04554041ab071c005105406c1dac000500401b6b6c00, 0xeee3b5aaa2a82d6e0d8e028028a36d800e38a20a82b6d8d5b828aa000edb6d6eaa2a882eed8db8e88822a2d580db828000a283603b548082aa0ed63b8d80aa200db8d563808220a9600ed588a028883580db800a02280db80d80822008055583800a2a28018e3b800, 0x1b1b6b6b40004041c6ddddc54054541ab1c1c044400001db7070051145401b07770040004001c1dac0051400001dc6b0000044000776dc0051114007006c0040404006c71c00514540076aac0044044006aadc00545140071c6c0040404006c01c00111140006ddc000, 0x1b5580d60aa2088e00d8db4aa0aa2155bb6d5808aa82b5838d602000282ee0e03baa8a888eeeeee0288080a2d5b5b5b2800008836d6d808008002edbbb63800a80adb638d5800808896d6edb880a22283b800d80888808000ee3802280a803b5b58020800801636d800, 0x1aaaac50155516c70006d55155041b1aadc4514044701dac005511011aaab71c00105516ab6b6ac5445515c1ac7704400051076b1b1d4045111addab1b40500141b1aaddc04550146b0076c45551046c6ac1c10105540706dac01401440071adc0005154001ab1c00, 0x1580e35b208aa206eeed6eca00a0a163b6d63a2828a2038ed836a0aa0ab56eeed80008a28d5b5600ea00a0aa0ed80d6a2008a25836eee0aa000a1b55bb6028208205b6e0e02a0aaa00356d6008aaa200600ee002aa0a000d5b600020820000d8e000000a000036e0000, 0x1db1db7014540106dac6c045044146dac6ab515055176c770704410111ac01dc000054146b06c6b04454415db706b751015441b1db1ac41450001dc006b04014440071b6dc15551141b6c06c15544041c7071c10014541b1daac045444401ac1dc0004054006c01c00, 0x109e1de76d2946d028fc391821830929ad2aa9796f97b3d3713032babbae8048c5aaa94786f5696b698229a2cf612b63d015281f19e5b98133aab5d8103bc46d282c020b6d81238a091f28038d3f82a849303580b1a2881e1dbb8045282800e80d801b2a88013d55800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anchors (j : Fin 10) : Cell 29 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 29 (k / 29), Fin.ofNat 29 k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks (j : Fin 10) : ℕ := masksTable[j.val]!

/- Materialize candidate witnesses. Their images are verified by dual_correct. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allRows : Array (Array ℕ) := chaseMasks (targetColumn anchors masks) seed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dual (c : Cell 29) : ℕ := (allRows[c.1.val]!)[c.2.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_0 : Quiet (generator (n := 29) masks (0 : Fin 10)) :=
  quiet_of_fast (masks 0) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_1 : Quiet (generator (n := 29) masks (1 : Fin 10)) :=
  quiet_of_fast (masks 1) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_2 : Quiet (generator (n := 29) masks (2 : Fin 10)) :=
  quiet_of_fast (masks 2) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_3 : Quiet (generator (n := 29) masks (3 : Fin 10)) :=
  quiet_of_fast (masks 3) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_4 : Quiet (generator (n := 29) masks (4 : Fin 10)) :=
  quiet_of_fast (masks 4) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_5 : Quiet (generator (n := 29) masks (5 : Fin 10)) :=
  quiet_of_fast (masks 5) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_6 : Quiet (generator (n := 29) masks (6 : Fin 10)) :=
  quiet_of_fast (masks 6) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_7 : Quiet (generator (n := 29) masks (7 : Fin 10)) :=
  quiet_of_fast (masks 7) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_8 : Quiet (generator (n := 29) masks (8 : Fin 10)) :=
  quiet_of_fast (masks 8) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quiet_9 : Quiet (generator (n := 29) masks (9 : Fin 10)) :=
  quiet_of_fast (masks 9) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quiet_generators (j : Fin 10) : Quiet (generator (n := 29) masks j) := by
  fin_cases j
  · exact quiet_0
  · exact quiet_1
  · exact quiet_2
  · exact quiet_3
  · exact quiet_4
  · exact quiet_5
  · exact quiet_6
  · exact quiet_7
  · exact quiet_8
  · exact quiet_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_correct (c : Cell 29) : xorFold (neighbors c) dual = targetColumn anchors masks c := by
  rw [xor_neighbors_fast]
  exact (by decide +kernel : ∀ x : Cell 29, fastXor dual x = targetColumn anchors masks x) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete (q : Board 29) :
    Quiet q ↔ ∃ x : Fin 10 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel29

end

section

namespace LightsOutBridge.Lower29

open OMA.S_oeis_a353071


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : ℕ := 0x401000000100401004000000000004812200000000010040141505415555555000002088922edbc773dcf00505410001fffefbfeffe108623849565dddf77ffffffffffebabeafafffffffffffffff77fffffffffffffffffffbfafffffffffffffffffff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lamps : ℕ := 0x8020000e01808000380c0380602001004400fc3f7000401128120483c9725c975fd7b43b8ef0025111e98ee1c559e362c7bdf550a0e50ffc73d69ab1049fd26b95772eea713d5f7929ca73dd5f57daefffff823ffffcbbffffeff5ffff5f27fffbfd7fffd0000001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem produces : (toggleMatrix 29).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 29,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedTable : Array ℕ := #[0x10000000001000010000100001000000000100000000000000100000000010000100001004010000100400004000040000401000010040100000000010040100001004000040100000000000000100000000000000100000000000000100001000000000000001000000040000401000000000100400004010000000001004000040000400004010000000001004000000000001000000000000000000000000100000000000000000000000010000000000004000040000401000010040000401000010040000400004000040000400004010000100401000010000100000000000000000000000010000100001000010000100001000000000000000000000000000001004000040100000000000000000000000000000000000000010040100001000010000100000000000000100001000010000100001000010000100001000000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000100001000000000000000000000000000000000000000000001004000040000400004010000000001004000040000400004000040000400004000040100001000010000100000000000000000000000010000100001000010000100001000000000000000000000000100401000000000100401000000000000000000000000000001004010000100001000000000100001000010000100000000010000100001000010000000001000010040000401000000000100400004010000000001004000040000400004010000000001004000000100001000000000100001000000000100001000000000000001000010000000001004010000100401000000000000000000010040100001004000040100001004010000000000000010000000001000010000100001000000000100000000000000100000000010000100400004000040000400004000040000400004000040000400004000040000400004000040100000000010000000000000000000000001000000000100001000000000100000000000000100401000010040000400004000040100001004010000000001004010000100400004000000100001000000000100001000000000100001000000000000001000010000000001000000000100400004010000000001004000040100000000000000000001004000040100000000000000100000000000000000000000010000000000000000000000001000000000000000000000000100401000000000100401000000000000000000000000000001004010000000000000000000100001000010000100000000000000000000000000000000001000010000000000000000000100400004010000000000000000000000000000000000000001004000000000000000000000100001000000000000000000000000000000000000000000001, 0x4000040000400000000000000000004000040000400000000040000400004000000000401000010000100400000000000000401000010000100400004010000100001004000000000400000000040000400000000040000400000000040000000004000000000400004000000000401004000040100400004010040000401004000000000000004010040000401004000000000400004000000000000000000040000400000000000000000004000040000000000000000000401000010040000401000010040000000000000000000000004010000100400000000000000400000000000000000004000000000000000000000000000004000000000000000000000000401004000040100400000000000000000000000000000000004010040000000000000000000400000000040000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004000000000000000000000000000000000000000400000000000000000004010040000401004000000000000000000000000000000000040100400000000000000400000000000000000004000000000000000000000000000004000000000000000000040100001004000040100001004000000000000000000000000401000010040000000004000040000000000000000000400004000000000000000000040000400000000000000401004000040100400004010040000401004000000000000004010040000401004000040000000004000040000000004000040000000004000000000400000000040000400004010000100001004000000000000004010000100001004000040100001000010040000000004000040000400000000000000000004000040000400000000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004000040000000000000000000400004000040000000004000040000400000000040100001000010040000000000000040100001000010040000401000010000100400000000040000000004000040000000004000040000000004000000000400000000040000400000000040100400004010040000401004000040100400000000000000401004000040100400000000040000400000000000000000004000040000000000000000000400004000000000000000000040100001004000040100001004000000000000000000000000401000010040000000000000040000000000000000000400000000000000000000000000000400000000000000000000000040100400004010040000000000000000000000000000000000401004000000000000000000040000000004000000000000000000000000000000000000000400, 0x1000010000000000000010000100000000000000100001000010000100000000000000100400004010000000001004000040100000000010040000400004000040100000000010040000001000010000100001000010000100001000010000000000000010000100001000010040100001004000040100000000010040000401000010040000401000010040000401000000000100001000010000000000000010000100001000000000000001000010000100000004000040100000000000000000000000000000100400004000040000401000000000000001000010000000001000000000000001000000000100001000010000100000000010000000000000000000100401000000000100401000000000000000000000000000001004010000100001000010000000001000010000000001000010000100001000010000100000000010040000400004000040000400004000040000400004000040000400004000040000400004000000000000000010000000000000010000000000000000000000000000000000100000004000040000401000010040000401000010040000400004000040000400004010000100401000010000000001000000000000001000000000100001000010000100000000010000000000000010040000400004000040000400004010000000000000000000100400004000040100000000000000000001000010000000000000000000100001000000000000000000010040100001004000040100000000010040000401000010040000401000010040000401000010000000000000000000000000000000000000000000010000100000000000000000000000000000100400004010000000001004000040100000000000000000001004000040100001000010000000000000010000100000000000000100001000010000100000000000000100400004000040000400004000040000400004000040000400004000040000400004000040000000000010000100000000000000100001000000000000000000000000100001000000040000401000000000100400004010000000001004000040000400004010000000001004010000000000000000000000000000000000000000000010000100000000000000000000000010040100000000010040000401000000000100401000000000100401000000000100400000010000100001000000000000001000010000100000000000000100001000010000000000000010040000400004000040000400004010000000000000000000100400004000040000000000010000000001000010000000001000000000000000000000000100000000010000000000000010040100000000010040100000000000000000000000000000100401000000000000000000010000000000000010000000000000000000000000000000000100000, 0x4000000000400004000000000400004000000000400000000040000000004000040000401004000040100001004000040100001004000040100400004010040000401000010040000000000000040000400000000040000400000000000000000000000000000400004000040100400000000000000000000000000000000004010040000401004000000000000000000040000400004000040000000004000040000400004000000000400004000040000400000000040100001000010040000401000010000100400000000000000401000010000100400000000040000000004000000000400000000040000000000000000000400000000040000000000000040100400000000000000401004000000000000000000000000401004000000000000000000040000000000000000000400000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000040000000000000000000000000000040000000000000000000401004000000000000004010040000000000000000000000004010040000000000000040000000004000000000400000000040000000000000000000400000000040000000004010000100001004000040100001000010040000000000000040100001000010040000400004000040000400000000040000400004000040000000004000040000400004000040100400000000000000000000000000000000004010040000401004000000000000000000000000000004000040000000004000040000000000000000000000000000040000400004010040000401000010040000401000010040000401004000040100400004010000100400004000000000400004000000000400004000000000400000000040000000004000040000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400000000040000400000000040000000004000000000400004000040100400004010000100400004010000100400004010040000401004000040100001004000000000000004000040000000004000040000000000000000000000000000040000400004010040000000000000000000000000000000000401004000040100400000000000000000004000040000400004000000000400004000040000400000000040000400004000040000000004010000100001004000040100001000010040000000000000040100001000010040000000004000000000400000000040000000004000000000000000000040000000004000000000000004010040000000000000040100400000000000000000000000040100400000000000000000004000000000000000000040000000000000000000000000000040000000, 0x100000000000000000000000010000000000000000000000001000000000000000000010040100000000000000000001004010000000000000000000100401000000000000001000000000100000000000000100000000010000000000000010000000001000000000100400004000040100000000010040000400004010000000001004000040000401000010000100001000010000100001000010000100001000010000100001000010000100001004010000000000000010040000401000000000000001004000040100000000000000100401000000000100000000010000100000000010000000001000010000000001000000000100000000010040100000000000000000001004010000000000000000000100401000000000100001000000000100001000010000100000000010000100001000010000000001000010040000400004000040000400004000040000400004000040000400004000040000400004000000000001000000000000000000000000100000000000000000000000010000000000004000040100001004000040000400004010000100400004000040000401000010040000401000000000100000000010000100000000010000000001000010000000001000000000100001004000040000401000000000100400004000040100000000010040000400004010000000000000000000000000000000000000000000000000000000000000000000000000000000100400004000040100000000010040000400004010000000001004000040000401000010000000001000000000100001000000000100000000010000100000000010000000001004000040100001004000040000400004010000100400004000040000401000010040000400000000000100000000000000000000000010000000000000000000000001000000000000400004000040000400004000040000400004000040000400004000040000400004000040100001000000000100001000010000100000000010000100001000010000000001000010000000001004010000000000000000000100401000000000000000000010040100000000010000000001000000000100001000000000100000000010000100000000010000000001004010000000000000010040000401000000000000001004000040100000000000000100401000010000100001000010000100001000010000100001000010000100001000010000100001004000040000401000000000100400004000040100000000010040000400004010000000001000000000100000000000000100000000010000000000000010000000001000000000000001004010000000000000000000100401000000000000000000010040100000000000000000001000000000000000000000000100000000000000000000000010000000000, 0x4000040000000004000000000400000000040000400000000040000400000000040000401000010040000401004000040100400004010000100400004010000100400004010040000400004000000000000000000000000000004000040000000004000040000000000000000000000000000040100400004010040000000000000000000000000000000000401004000040000400004000040000000004000040000400004000000000400004000040000400004010000100001004000000000000004010000100001004000040100001000010040000000004000000000400000000000000000004000000000400000000040000000004000000000000004010040000000000000000000000004010040000000000000040100400000000000000000004000000000000000000000000000004000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000004000000000000000000040100400000000000000000000000040100400000000000000401004000000000000004000000000400000000000000000004000000000400000000040000000004000000000401000010000100400000000000000401000010000100400004010000100001004000000000400004000040000400000000040000400004000040000000004000040000400004000000000000000000040100400004010040000000000000000000000000000000000401004000040000400000000000000000000000000000400004000000000400004000000000000004010000100400004010040000401004000040100001004000040100001004000040100400004000040000000004000000000400000000040000400000000040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000400004000000000400000000040000000004000040000000004000040000000004000040100001004000040100400004010040000401000010040000401000010040000401004000040000400000000000000000000000000000400004000000000400004000000000000000000000000000004010040000401004000000000000000000000000000000000040100400004000040000400004000000000400004000040000400000000040000400004000040000401000010000100400000000000000401000010000100400004010000100001004000000000400000000040000000000000000000400000000040000000004000000000400000000000000401004000000000000000000000000401004000000000000004010040000000000000000000400000000000000000000000000000400000000000000000004000000000000, 0x1000000000000001000010000100001000000000000001000010000000000000010000100401000000000100400004000040000401000000000100400004010000000001004000040100001000010000100000000000000100001000010000100001000010000100001000000000100400004010000100400004010000100400004010000000001004000040100001004000000100001000010000000000000010000100001000000000000001000010000100000000000000000001004000040000400004010000000000000000000000000000010040000400000010000000001000010000100001000000000100000000000000100000000010000100001004010000000000000000000000000000010040100000000010040100000000000000100000000010000100001000010000100001000000000100001000000000100001000010040000400004000040000400004000040000400004000040000400004000040000400004000000100000000000000000000000000000000001000000000000001000000000000000004010000100400004000040000400004000040100001004000040100001004000040000400000010000000001000010000100001000000000100000000000000100000000010000100400004000040100000000000000000001004000040000400004000040000401000000000100000000000000000001000010000000000000000000100001000000000000000000010000100400004010000100400004010000100400004010000000001004000040100001004000000000000000000000100001000000000000000000000000000000000000000000001000010040000401000000000000000000010040000401000000000100400004010000000001000000000000001000010000100001000000000000001000010000000000000010000100400004000040000400004000040000400004000040000400004000040000400004000040000001000010000000000000000000000001000010000000000000010000100000000000040100000000010040000400004000040100000000010040000401000000000100400004000000000000000000000100001000000000000000000000000000000000000000000001004010000000001004010000000001004010000000001004000040100000000010040100000000010000100001000000000000001000010000100000000000000100001000010000000400004000040100000000000000000001004000040000400004000040000401000000000100000000010000000000000000000000001000000000100001000000000100000000000000100401000000000000000000000000000001004010000000001004010000000000000000000100000000000000000000000000000000001000000000000001000000000000000, 0x40000400004000000000400004000040000000000000000000400004000040000000004010000100001004000040100001000010040000000000000040100001000010040000400004000000000400000000040000000004000040000000004000040000000004000040100400004010040000000000000040100400004010040000401004000040100400000000000000400004000000000000000000040000400000000000000000004000040000000004010000100400000000000000000000000040100001004000040100001004000000000000000000040000000000000000000000000000040000000000000000000400000000000000401004000000000000000000000000000000000040100400004010040000000000000000000400000000000000000000000000000000000000040000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000400000000000000000004010040000000000000000000000000000000000401004000040100400000000000000000000000040000000000000000000000000000040000000000000000000400000000000000401000010040000000000000000000000004010000100400004010000100400000000000000000004000040000000000000000000400004000000000000000000040000400000000040100400004010040000000000000040100400004010040000401004000040100400000000040000400000000040000000004000000000400004000000000400004000000000400000000040100001000010040000401000010000100400000000000000401000010000100400000000040000400004000000000400004000040000000000000000000400004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000004000040000400000000040000400004000000000000000000040000400004000000000401000010000100400004010000100001004000000000000004010000100001004000040000400000000040000000004000000000400004000000000400004000000000400004010040000401004000000000000004010040000401004000040100400004010040000000000000040000400000000000000000004000040000000000000000000400004000000000401000010040000000000000000000000004010000100400004010000100400000000000000000004000000000000000000000000000004000000000000000000040000000000000040100400000000000000000000000000000000004010040000401004000000000000000000040000000000000000000000000000000000000004000000000400000000000000000, 0x1000010000000001000000000000001000000000100001000010000100000000010000000400004010000100401000000000100401000010040000400004000040100001004010000000001000000000000001000010000000000000010000000000000010000000000000010040100000000010040000400004000040100000000010040000401000000000100400004000000000001000000000000000000000000100000000000000000000000010000000000004010000100400004000040000400004000040100001004000040100001004000040000400000000000100001000010000100001000010000000000000000000000001000010000100401000000000000000000000000000000000000000100400004010000000000000000000000001000010000100001000010000100001000010000000000000010000100001000010040000400004000040000400004000040000400004000040000400004000040000400004010000000000000000000000000000000000000000000010000100000000000000000000000010040000400004000040000400004000040000401000000000100400004000040000400000000000100001000010000100001000010000000000000000000000001000010000100001004010000000000000000000000000000010040100000000010040100000000000000100001000000000100001000010000100000000010000100001000010000000001000010040100000000010040000400004000040100000000010040000401000000000100400004010000000001000010000000000000010000100000000010000100000000010000100000000000000100401000010040000401000010040100000000000000000001004010000100401000010000000001000000000000001000000000100001000010000100000000010000000400004000040000400004000040000400004000040000400004000040000400004000040000000000010000000001000010000000001000000000000000000000000100000000010040000401000010040100000000010040100001004000040000400004010000100401000010000000001000010000000000000010000100000000010000100000000010000100000000010040000401000000000000000000010040000401000000000100400004010000000000000000000100000000000000000000000010000000000000000000000001000000000000001004010000000000000000000000000000010040100000000010040100000000000000100001000000000000000000000000000000000010000100001000010000000000000000040100000000000000000000000000000000000000010040000401000000000000000000010000000000000000000000000000000000000000000010000100000000000000000000, 0x4010040000401004000040100001000010040000000004010040000000000000040100400004000000000400000000000000400000000040000400004000040000000004000000100400000000000000000004010040000401000010000100400004010040000401000010040000000000000040000400004000040000000000000040000400000000000000400004000000000000004010000100400004010000100001004000040100001004000000000000004000000000400004000040000400004000040000000004000040000000004000040000401004000040100400000000040100400000000040100001004000040100001000010000100400000000000000000000000000000000000000000000400004000000000000000000000000000004010040000000004010040000000004010040000401000010000100001000010040000400004000040000400004000040000400004000040000400004000040000400004010000100400004010000100400004010000100400004010040000000000000000000000000000040000400004000040000400004000040000400000000000000400004000040000401004000040100400000000040100400000000040100001004000040100001000010000100000004000000000000000000000000000000000040000000000000040000000000000000100001000010040000000004010040000000000000040100400000000040100001000010040000000000000040000400004000040000000000000040000400000000000000400004000040100001000010000100400004010040000000000000040100400004010040000000000000000000400000000040000400000000040000000000000000000000004000000000400004010040000401004000040100001000010040000000004010040000000000000040100400004000040000400004000040000400004000040000400004000040000400004000040100400004010040000401004000000000000004010000100400004010000100001004000040000400000000040000000000000040000000004000040000400004000000000400000000040100001000010000100400004010040000000000000040100400004010040000000000000040000400000000000000000000000040000400000000000000400004000000000000000000000000401000010040000401000010000100400004010000100400000000000000000004000000000000000000000000000000000040000000000000040000000000000000000401004000040100001004000040100001004000000000401004000000000000000000040000000000000000000000000000000000000000000040000400000000000000000000010000100400004010000100400004010000100400004010040000000000000000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def paddedMasks (i : Fin 10) : ℕ := paddedTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heavy : allHeavy (29*29) 443 Kernel29.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (29*29) (Kernel29.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 10, dilate (29*29) (Kernel29.masks j) = paddedMasks j) i
  rw [hm, show dilate (29*29) witness = 0x10000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000010000000000000000000000001000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000004000000000000000010000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000100001000000000000001000010000100000000000000100001000010000000000000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000400000000000000400000000040000000004000000100000004000000000400004010040000401000010040000401004010000000001004010000100401000000040100401000010040100000004010040100000000000000000000000010000100000000000000100001000010000000000000010000000000000000000000000000000000000001004010040100401004010040100401004010040000401004010040000401004010040100401004000040100401004010040100401004000000000001000000000000400000000000100400000000040000000004010040000000000010000000400000010000100001000010040000001000010040100001004010000100401000010040100401000010040100001004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040000400004010040000400004000040100401004000040000400004010040100400004000040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010000100401000010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040000401004010040100400004000040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401 from by decide +kernel]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 443 ≤ worstCost 29 :=
  lower_of_packed_witness Kernel29.masks witness (fun q => (Kernel29.complete q).mp) heavy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum : witnessCost (maskBoard witness : Board 29) = 443 :=
  witnessCost_eq_of_packed Kernel29.masks witness (fun q => (Kernel29.complete q).mp)
    heavy (by decide +kernel)


end LightsOutBridge.Lower29

end

section

/- A finite, exact branch-and-bound certificate for signed integer linear inequalities.
The candidate row weights may be produced by an untrusted LP solver. -/
namespace LightsOutBounds

abbrev Box (k : ℕ) := Fin k → ℤ × ℤ
abbrev Signs (r k : ℕ) := Fin r → Fin k → ℤ
abbrev Weights (r : ℕ) := List (Fin r × ℕ)

def mass {r : ℕ} : Weights r → ℤ
  | [] => 0
  | p :: l => p.2 + mass l

def combination {r k : ℕ} (a : Signs r k) (j : Fin k) : Weights r → ℤ
  | [] => 0
  | p :: l => p.2 * a p.1 j + combination a j l

private theorem combine_lower {r k : ℕ} (a : Signs r k) (x : Fin k → ℤ) (h : ℤ)
    (rows : ∀ s, -h ≤ ∑ j, a s j * x j) (w : Weights r) :
    -h * mass w ≤ ∑ j, combination a j w * x j := by
  induction w with
  | nil => simp [mass, combination]
  | cons p l ih =>
    simp only [mass, combination, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hp := mul_le_mul_of_nonneg_left (rows p.1) (Int.natCast_nonneg p.2)
    linarith

private theorem interval_bound {u l c x : ℤ} (hl : l ≤ x) (hu : x ≤ u) :
    c*x ≤ max (c*l) (c*u) := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)

/- A leaf checks whether a nonnegative integer combination of rows contradicts the box. -/
def cuts {r k : ℕ} (a : Signs r k) (h : ℤ) (b : Box k) (w : Weights r) : Bool :=
  decide ((∑ j, max (combination a j w * (b j).1) (combination a j w * (b j).2)) < -h * mass w)

theorem cuts_sound {r k : ℕ} (a : Signs r k) (h : ℤ) (b : Box k) (w : Weights r)
    (hc : cuts a h b w = true) (x : Fin k → ℤ) (hb : ∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2)
    (hr : ∀ s, -h ≤ ∑ j, a s j * x j) : False := by
  have h₁ := combine_lower a x h hr w
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    interval_bound (c := combination a j w) (hb j).1 (hb j).2)
  exact (not_lt_of_ge (h₁.trans h₂)) (of_decide_eq_true hc)

inductive Tree (k : ℕ) where
  | empty (i : Fin k)
  | leaf (index : ℕ)
  | split (i : Fin k) (cut : ℤ) (left right : Tree k)
deriving Inhabited

def below {k : ℕ} (b : Box k) (i : Fin k) (c : ℤ) : Box k :=
  Function.update b i ((b i).1, c)

def above {k : ℕ} (b : Box k) (i : Fin k) (c : ℤ) : Box k :=
  Function.update b i (c + 2, (b i).2)

def check {r k : ℕ} (a : Signs r k) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → Box k → Bool
  | .empty i, b => decide ((b i).2 < (b i).1)
  | .leaf id, b => cuts a h b (ws id)
  | .split i c l t, b => decide (c % 2 = parity i % 2) &&
      check a h parity ws l (below b i c) && check a h parity ws t (above b i c)

theorem check_sound {r k : ℕ} (a : Signs r k) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) (t : Tree k) (b : Box k) (hc : check a h parity ws t b = true)
    (x : Fin k → ℤ) (hb : ∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2)
    (hp : ∀ j, x j % 2 = parity j % 2) (hr : ∀ s, -h ≤ ∑ j, a s j * x j) : False := by
  induction t generalizing b with
  | empty i =>
    have hbad : (b i).2 < (b i).1 := of_decide_eq_true hc
    exact (not_lt_of_ge (le_trans (hb i).1 (hb i).2)) hbad
  | leaf id => exact cuts_sound a h b (ws id) hc x hb hr
  | split i c l t hl ht =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hx : x i ≤ c
    · apply hl (below b i c) hc.1.2
      intro j
      by_cases hj : j = i
      · subst j
        simpa [below] using And.intro (hb i).1 hx
      · simpa [below, Function.update_of_ne hj] using hb j
    · have hxi : c + 2 ≤ x i := by
        have := hp i
        have := hc.1.1
        omega
      apply ht (above b i c) hc.2
      intro j
      by_cases hj : j = i
      · subst j
        simpa [above] using And.intro hxi (hb i).2
      · simpa [above, Function.update_of_ne hj] using hb j

end LightsOutBounds

end

section

namespace LightsOutBounds

namespace N4
def columns : Array ℕ := #[1,2,4,5,6,7,8,9,10,11,13,14]
def counts : Array ℕ := #[1,1,1,2,2,1,1,2,2,1,1,1]
def distinguished : Array Bool := #[true,true,true,false,false,false,true,false,false,false,false,false]
def negMasks : Array ℕ := #[43690,52428,61680,23130,15420,38550,65280,21930,13260,39270,42330,49980]
def signs : Signs 16 12 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 12 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,1,0,0,1,1,0,0,1,1,1]
def high : Array ℤ := #[-1,-1,-1,0,0,-1,-1,0,0,-1,-1,-1]
def bounds : Box 12 := fun j => (low[j.val]!, high[j.val]!)
end N4

namespace N9
def columns : Array ℕ := #[1,2,4,6,8,16,17,18,19,21,23,32,46,50,62,64,71,82,87,102,103,110,111,114,121,128,132,136,138,140,142,144,153,155,157,159,164,174,180,181,182,188,189,190,196,199,210,211,214,215,218,219,228,233,249]
def counts : Array ℕ := #[1,1,1,2,1,1,2,2,1,1,2,1,2,1,1,1,2,1,1,2,1,1,2,2,1,1,2,2,1,1,2,2,2,1,1,4,1,1,2,1,1,1,2,2,1,1,2,1,1,2,1,2,2,1,2]
def distinguished : Array Bool := #[true,true,true,false,true,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
def negMasks : Array ℕ := #[77194726158210796949047323339125271902179989777093709359638389338608753093290,92633671389852956338856788006950326282615987732512451231566067206330503711948,108980789870415242751596221184647442685430573802955824978313020242741769072880,27245197467603810687899055296161860671357643450738956244578255060685442268220,115341536360906404779899502576747487978354537254490211650198994186870666100480,115790322417210952336529717160220497262186272106556906860092653394915770695680,38597952019140479503537417619051772814784565741574740406274171540303496194730,23159477939526384936938957710818027925304224468578307115510475169381041294540,69474900178368668636734337435519262593745248287567606987801564282148405995110,74923773382938349072004382109013525495914780501566348149247574766003390077530,47679407360089946895654158741542210985067119431572642342017522346728469665430,115792089210356248762697446947946071893095522863849111501270640965525260206080,27483725475159068949633298535914825811957281742591130346545330487179234558780,92632611281614336133942578740773434686498802409732325659866531647483773439180,88307435665993325902389945435070153035465176252295806607398019318328634622780,115792089237316195417293883273301227089774477609353836086800156426807153786880,47679095568306668704931070603939729250786847872255537184363257105806460884630,92632611297789810482865881192049661207221648733915478312987762058596051045580,68112681877226248526809136236022103126807538333142398576569665549438766651030,27245197481876723629331746951388308968251675791892732113463371777822638750780,68112993664251889072603407688662502246096097846462798655150598746001206843030,88308363762157126470640376224202667795848010690549952160186699232221744382780,47758604904158421458833864597724382636897319546910391972909489594534838299030,23159477955701859293394552371980943444098347850401008720858664343922613144780,77043957500313611755645608660315782013636385205749194019754478457282673071530,115792089237316195423570985008687907852929702298719625575994209400481361428480,6811299366900952671974763824040465168139660009967920058318129595258214871280,450552876409790643671482431940419875253081666266458646780615209739354177280,92363339664007081952653898547786074357464138732752576043497698080486891205580,108583243214759545124827266097641189854324913509191302642918359763559985975280,27483725460997229263960428348365612370021039626997669645815051348194512126780,1766820105243087041267848467410591423984541569332480386830530571262689280,38748131728086141902045184738781673057012674580850123611775224979685161391530,69384792353001271197629677163681322448408382984002377064500932218519406877030,74791261875045117543909293473957731164537037408088068850276057025372509021530,47758914264825885812511211922575687583893765287659609921400432991106998299030,108980789846627054521413687601639940367329328948349412028320065128531728855280,88308363762157126473937686472773082041133955376306495604609977949715320062780,6812858349604805914495659803712364574194335145297180029814253892370233815280,74923773375009194977548770071221150377448544728661316016366971374485341821530,88545956380090072790159392124722907538099386645334143213677514870908363422780,108581696364216811362792914055554285774387395378806239247075901803390473015280,41000827370138526494783018653940509977384191317491629610613088737478595421530,27484653571322869521181039573617754817983550505228707683320526124296219902780,108980789870415242746057602006365077305575465488360825199415453742397364695280,68112993669009526718639914404748178602423086963928390655666124351644724795030,23159477939526384940705103816638246646252499121216490907060826482502605720780,69474900178368668635478955400245856353429156736688212390618113844441217853030,88545956394362550156856423699378401526972486343058921236788761581710058142780,47679407360089946896761848772665804726522494329407402280708802144705400379030,92362287821687618165581208906542223796275209332660619505060820050535395832780,46407296884314924227186920370277863970088253332873502857951449321763621149030,6811299390689140907695916582751212329629713911751065435356387057486240215280,77044541857157486189583011883514255251582496176774891089616762210869565871530,38748131737002583667925376348372125839746140777003486844558916551768586671530]
def signs : Signs 256 55 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 55 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,1,-2,1,1,-2,-2,-1,-1,-2,1,-2,-1,-1,1,-2,-1,-1,-2,-1,-1,-2,-2,-1,1,-2,-2,-1,-1,-2,-2,-2,-1,-1,-4,-1,-1,-2,-1,-1,-1,-2,-2,-1,-1,-2,-1,-1,-2,-1,-2,-2,-1,-2]
def high : Array ℤ := #[1,1,1,2,1,1,2,2,1,1,2,1,2,1,1,1,2,1,1,2,1,1,2,2,1,1,2,2,1,1,2,2,2,1,1,4,1,1,2,1,1,1,2,2,1,1,2,1,1,2,1,2,2,1,2]
def bounds : Box 55 := fun j => (low[j.val]!, high[j.val]!)
end N9

namespace N16
def columns : Array ℕ := #[1,2,3,4,8,9,10,11,16,20,23,28,32,33,34,35,40,41,42,43,45,47,49,56,64,68,74,78,80,82,84,93,99,101,114,127,128,132,139,140,144,148,151,155,163,166,180,186,192,196,197,198,208,209,212,217,232,233,244,254]
def counts : Array ℕ := #[5,3,4,3,5,3,5,6,5,4,3,3,3,4,6,4,4,4,5,3,3,6,4,3,3,6,5,4,5,5,5,4,4,4,4,5,5,4,5,4,3,4,5,3,6,4,3,4,4,4,6,4,6,5,3,3,3,5,6,5]
def distinguished : Array Bool := #[true,true,false,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
def negMasks : Array ℕ := #[77194726158210796949047323339125271902179989777093709359638389338608753093290,92633671389852956338856788006950326282615987732512451231566067206330503711948,46316835694926478169428394003475163141307993866256225615783033603165251855974,108980789870415242751596221184647442685430573802955824978313020242741769072880,115341536360906404779899502576747487978354537254490211650198994186870666100480,38747547371241995355747489146876109242728477358930305476238724609651864393130,23428749573309113470917086460901833495603265379818324241446670694208104051660,69385142967107759125408294518824660736978901317154267945822832440539385076070,115790322417210952336529717160220497262186272106556906860092653394915770695680,6812858325817343631128823690335239218795627826582083631172443717816089047280,47679407360089946895654158741542210985067119431572642342017522346728469665430,108581696387819157208156895413185285640639031045235615051175752365691278135280,115792089210356248762697446947946071893095522863849111501270640965525260206080,38597363088092047361481507689809914604481482155810672192548175683433666357930,23158417863639207081238319838182683146758674014202984330803682627015347588300,69475253536997727921967883393064377519927098439026047916037161796270303897190,450552903159932272164681675088934154465983440165217748160031361154940993280,77044541857157486191659096114095627184024661963705303443585045551557106095530,92363339647956996975557979001896965789936397668413320582670048389637539115980,46406946275558464623861330338492949972201190554289269165415039875396240054630,41000311761158637288367606966327771640702930893804086645737980050191381341530,68033484333157773965836223827153663298194229196229999244123279176215674907030,77194137209189341279650540413471443237670442375549195153138647361471680719530,115339783263624639849593903595715663354425339736274050685326221375548252225280,115792089237316195417293883273301227089774477609353836086800156426807153786880,6811299366900952677513383002322830547394270029996557842901117513206045143280,92363339664007081948916946930999451179398966057760491250319915570867615839180,27483725460997229267257738598471456350666780222578920933913094739035049214780,1766820105243093318178024834441792323898330994954864297175246224087777280,92632611297789810482865881192049661207221648733915478312987762058596051045580,108979230911498851786903711162734699927497722334430864803933159731367573975280,74791261875045117542077510348558792098126556730240124574815839695901840221530,46316835700318467502858521962116265831245739417358763166250744362972637193830,40867796209335112110422300530479706727533149810082754294025780767215494781530,23159477955701859293394552371980943444098347850401008720858664343922613144780,68033174967769840440887906939858451149165141500841470725624743655717445659030,115792089237316195423570985008687907852929702298719625575994209400481361428480,6811299366900952671974763824040465168139660009967920058318129595258214871280,46406946270208436298162690489863247116358610199509517345139156645113122691430,108583243214759545124827266097641189854324913509191302642918359763559985975280,1766820105243087041267848467410591423984541569332480386830530571262689280,108979230911498851792442161318352668634174116854512296319148169774590654935280,68112681877226248527916826267145696868142817237158684879612667558083382843030,69384792353001271197629677163681322448408382984002377064500932218519406877030,46316835700318467501603101615623530333410942699967012551114770095719527638630,27245197481876723626008575445966362062218390363502804014574028129211466398780,6812858349604805914495659803712364574194335145297180029814253892370233815280,92362287805638022994470539159166979583106626404090732934324826667571622392780,6277101735386680763835789423207666416083908700390324961280,108980789870415242746057602006365077305575465488360825199415453742397364695280,40867796201405716033694789337003579466988167947640100959833238091142964861530,27245197467603810691222226803131279899270708439495956111916794960892084894780,115790322417210952330252806983853466060605814352159933874175401206379829985280,38597952019140479505629721011174116548644718326373731401579922269815476431530,6812858325817343636667273845953207926072502315755883324628842707700742615280,77043957509230053519449779394454103854212890666064913956024363140944804271530,450552903159932278392934366833049951792480800956454810064881383217561665280,77044541857157486189583011883514255251582496176774891089616762210869565871530,108979230887711389503536875051936616400653347175501074684282335165330029015280,88307435665993325899092735810887445594046697744999897886175064780961000702780]
def signs : Signs 256 60 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 60 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,-4,1,1,-3,-5,-6,1,-4,-3,-3,1,-4,-6,-4,-4,-4,-5,-3,-3,-6,-4,-3,1,-6,-5,-4,-5,-5,-5,-4,-4,-4,-4,-5,1,-4,-5,-4,-3,-4,-5,-3,-6,-4,-3,-4,-4,-4,-6,-4,-6,-5,-3,-3,-3,-5,-6,-5]
def high : Array ℤ := #[5,3,4,3,5,3,5,6,5,4,3,3,3,4,6,4,4,4,5,3,3,6,4,3,3,6,5,4,5,5,5,4,4,4,4,5,5,4,5,4,3,4,5,3,6,4,3,4,4,4,6,4,6,5,3,3,3,5,6,5]
def bounds : Box 60 := fun j => (low[j.val]!, high[j.val]!)
end N16

namespace N29
def columns : Array ℕ := #[1,2,4,8,16,17,18,19,21,32,33,37,41,45,53,55,56,64,66,70,74,78,81,85,94,96,102,103,105,107,117,128,129,130,131,138,144,145,146,147,149,154,159,162,170,173,191,196,202,203,223,234,243,252,255]
def counts : Array ℕ := #[3,3,9,9,3,6,6,3,1,1,18,9,9,18,2,3,3,1,18,9,9,18,3,2,3,4,6,9,6,9,1,3,6,6,3,1,6,3,3,6,6,6,2,3,2,3,1,3,2,3,1,1,6,6,2]
def distinguished : Array Bool := #[true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
def negMasks : Array ℕ := #[77194726158210796949047323339125271902179989777093709359638389338608753093290,92633671389852956338856788006950326282615987732512451231566067206330503711948,108980789870415242751596221184647442685430573802955824978313020242741769072880,115341536360906404779899502576747487978354537254490211650198994186870666100480,115790322417210952336529717160220497262186272106556906860092653394915770695680,38597952019140479503537417619051772814784565741574740406274171540303496194730,23159477939526384936938957710818027925304224468578307115510475169381041294540,69474900178368668636734337435519262593745248287567606987801564282148405995110,74923773382938349072004382109013525495914780501566348149247574766003390077530,115792089210356248762697446947946071893095522863849111501270640965525260206080,38597363088092047361481507689809914604481482155810672192548175683433666357930,74924293027981083314994890870109282740299854253711114220182276992653239933530,77044541857157486191659096114095627184024661963705303443585045551557106095530,41000311761158637288367606966327771640702930893804086645737980050191381341530,40868315862307000446022214937466757475721359942177123372602449041443227261530,68112681872468756071243459044470271797183171767206177208004597781464567355030,115339783263624639849593903595715663354425339736274050685326221375548252225280,115792089237316195417293883273301227089774477609353836086800156426807153786880,23158417847463239088480458042969590028751301166900149579485973350246211439820,88546891769712384732348758205556627954179425714514516525825396698406876625980,92363339664007081948916946930999451179398966057760491250319915570867615839180,27483725460997229267257738598471456350666780222578920933913094739035049214780,77194137218175715917941263997513791304738690333428724404872664256534057167530,40868315854377846353412752951547038593014082332283421091660669428152895101530,88307435680154733406311124623930662635319808248175998618885477849458060542780,26959946667150639793205513449688727755512687752338553799036926689280,27245197481876723629331746951388308968251675791892732113463371777822638750780,68112993664251889072603407688662502246096097846462798655150598746001206843030,38747547380158709233987973125173652601574943737212711931292331897271081391530,69385142961757730798464004131846134721671021490184824072790668067967854877030,74923773375009194975702620020208174751407857275182670891723952621620266621530,115792089237316195423570985008687907852929702298719625575994209400481361428480,38597363079105398474523661669562635951203422344187167500973652871781632617130,23158417847463239084714197001737581570858166353280675885969541566041686854860,69475253542389717254142591005212744711893934326000150730981875483261524141670,92363339664007081952653898547786074357464138732752576043497698080486891205580,1766820105243087041267848467410591423984541569332480386830530571262689280,77194137218175715920033567389636135038371994929903931866176112495084998863530,92632611297789810486632027297869879927761597007570851743333968887987746098380,46317189058947526786836647573168645259592790774570092111860399709279504393830,40868315854377846351566602899674382357455284158922943919922332747078534781530,23429801415628577254252938526331848361314820379273996885412371360268038648780,47758914264825885812511211922575687583893765287659609921400432991106998299030,92633671373676988342332665170505224706307141231380090425570857728667676363980,23428749589359198448013006006790942063536167550202573290196781265429975544780,74791777476157558135203378042360136212467749579201511789107228640489206621530,68033174967769840441986976814586020296185472942017473465198213963843346459030,108980789870415242746057602006365077305575465488360825199415453742397364695280,23428749573309113474654038077688456674073599160949736543628919842689503736780,69385142967107759124162643979895786344155456723443797178428749391045585181030,68033174972490309609960703210872856829470350273949793044826447311773868059030,92363339647956996971821027386850496311540499251938578345527138376399966712780,46317189064339351572321845793556283765857498568479302349096655554045246269030,7210392873099384066273420326771467814282149979187588908985004042282505015280,47758914269546354982683078068829456704164423862093743397580034411621752859030]
def signs : Signs 256 55 := fun s j => if (negMasks[j.val]!).testBit s.val then -1 else 1
def parity : Fin 55 → ℤ := fun j => (counts[j.val]! : ℤ) % 2
def low : Array ℤ := #[1,1,1,1,1,-6,-6,-3,-1,1,-6,-5,-5,-6,-2,-3,-3,1,-6,-5,-5,-6,-3,-2,-3,-4,-6,-5,-6,-5,-1,1,-6,-6,-3,-1,-6,-3,-3,-6,-6,-6,-2,-3,-2,-3,-1,-3,-2,-3,-1,-1,-6,-6,-2]
def high : Array ℤ := #[3,3,5,5,3,6,6,3,1,1,6,5,5,6,2,3,3,1,6,5,5,6,3,2,3,4,6,5,6,5,1,3,6,6,3,1,6,3,3,6,6,6,2,3,2,3,1,3,2,3,1,1,6,6,2]
def bounds : Box 55 := fun j => (low[j.val]!, high[j.val]!)
end N29

end LightsOutBounds

end

section

/- Signed column imbalances connect a finite Walsh certificate to the square
Lights Out board. Averaging over the unused kernel coordinates removes the
columns outside the projected character space. -/

namespace LightsOutBridge.Walsh

open OMA.S_oeis_a353071
open scoped BigOperators

def spin (z : ZMod 2) : ℤ := if z = 0 then -1 else 1

def phase (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

theorem spin_translate (a q : ZMod 2) : spin (a + q) = spin a * phase q := by
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases q with rfl | rfl <;> decide

theorem twice_weight {n : ℕ} (a : Board n) :
    2 * (weight a : ℤ) = (n:ℤ)^2 + ∑ c, spin (a c) := by
  rw [weight_eq_sum, Nat.cast_sum, Finset.mul_sum]
  have he : ∀ z : ZMod 2, 2 * (bitWeight z : ℤ) = 1 + spin z := by decide
  simp_rw [he]
  simp [Finset.sum_add_distrib, Cell, sq]

def fiber {n k : ℕ} (tag : Cell n → Option (Fin k)) (j : Fin k) : Finset (Cell n) :=
  Finset.univ.filter (fun c => tag c = some j)

def imbalance {n k : ℕ} (tag : Cell n → Option (Fin k)) (a : Board n) (j : Fin k) : ℤ :=
  ∑ c ∈ fiber tag j, spin (a c)

theorem imbalance_bounds {n k : ℕ} (tag : Cell n → Option (Fin k)) (a : Board n) (j : Fin k) :
    -((fiber tag j).card:ℤ) ≤ imbalance tag a j ∧
    imbalance tag a j ≤ (fiber tag j).card ∧
    imbalance tag a j % 2 = ((fiber tag j).card:ℤ) % 2 := by
  generalize hs : fiber tag j = s
  unfold imbalance
  rw [hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    simp only [Finset.sum_insert hc, Finset.card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one]
    have hz : spin (a c) = -1 ∨ spin (a c) = 1 := by by_cases h : a c = 0 <;> simp [spin,h]
    rcases hz with hz | hz <;> rw [hz] <;> omega

def selectedSign {r k : ℕ} (sig : Fin r → Fin k → ℤ) (s : Fin r) :
    Option (Fin k) → ℤ
  | none => 0
  | some j => sig s j

theorem collect_signs {n r k : ℕ} (tag : Cell n → Option (Fin k))
    (a : Board n) (sig : Fin r → Fin k → ℤ) (s : Fin r) :
    ∑ c, spin (a c) * selectedSign sig s (tag c) = ∑ j, sig s j * imbalance tag a j := by
  simp only [imbalance, fiber, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  cases tag c with
  | none => simp [selectedSign]
  | some j => simp [selectedSign, mul_ite, mul_comm]

theorem rows_of_weight {n r k t K : ℕ} (ht : 0 < t) (a : Board n)
    (q : Fin r → Fin t → Board n) (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (hsize : (n:ℤ)^2 + fixed.card - 2*(K+1:ℤ) ≤ h)
    (hq : ∀ s u, K < weight (a + q s u))
    (htable : ∀ s c, ∑ u, phase (q s u c) =
        (t:ℤ) * (selectedSign sig s (tag c) + if c ∈ fixed then 1 else 0)) :
    ∀ s, -h ≤ ∑ j, sig s j * imbalance tag a j := by
  intro s
  have lower (u : Fin t) : 2*(K+1:ℤ) - (n:ℤ)^2 ≤ ∑ c, spin (a c) * phase (q s u c) := by
    have he := twice_weight (a + q s u)
    simp only [Pi.add_apply, spin_translate] at he
    have hb := hq s u
    omega
  have hl := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) (fun u _ => lower u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  rw [Finset.sum_comm] at hl
  simp_rw [← Finset.mul_sum, htable, mul_left_comm (spin _) (t:ℤ),
    ← Finset.mul_sum, mul_add, Finset.sum_add_distrib, collect_signs] at hl
  have hp : (0:ℤ) < t := by exact_mod_cast ht
  have hv := (mul_le_mul_iff_right₀ hp).mp hl
  have hfixed : ∑ c : Cell n, spin (a c) * (if c ∈ fixed then 1 else 0) ≤ (fixed.card:ℤ) := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    calc
      _ ≤ ∑ _c ∈ fixed, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro c _
        simp only [spin]
        split <;> decide
      _ = _ := by simp
  linarith

theorem column_clip {r k : ℕ} (hr : 0 < r) (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (x : Fin k → ℤ) (rows : ∀ s, -h ≤ ∑ j, sig s j * x j)
    (hsign : ∀ s j, sig s j = 1 ∨ sig s j = -1)
    (hmean : ∀ j, ∑ s, sig s j = 0)
    (horth : ∀ i j, ∑ s, sig s i * sig s j = if i = j then r else 0) :
    ∀ j, -h ≤ x j ∧ x j ≤ h := by
  intro i
  have step (b : ℤ) (hb : b = 1 ∨ b = -1) : -h ≤ b * x i := by
    have hn (s : Fin r) : 0 ≤ 1 + b * sig s i := by
      rcases hb with rfl | rfl <;> rcases hsign s i with hs | hs <;> norm_num [hs]
    have hl := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (fun s _ => mul_le_mul_of_nonneg_left (rows s) (hn s))
    have vleft : ∑ s, (1 + b * sig s i) * (-h) = (r:ℤ)*(-h) := by
      simp [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hmean]
    have dsum (j : Fin k) : ∑ s, (1 + b * sig s i) * sig s j =
        b * (if i = j then (r:ℤ) else 0) := by
      simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hmean, horth]
    have vright : ∑ s, (1 + b * sig s i) * (∑ j, sig s j * x j) = (r:ℤ)*(b*x i) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, dsum]
      simp [mul_ite, mul_comm, mul_left_comm]
    rw [vleft,vright] at hl
    exact (mul_le_mul_iff_right₀ (show (0:ℤ) < r by exact_mod_cast hr)).mp hl
  have hh := step 1 (Or.inl rfl)
  have hh' := step (-1) (Or.inr rfl)
  constructor <;> linarith

theorem quiet_add {n : ℕ} {a b : Board n} (ha : Quiet a) (hb : Quiet b) : Quiet (a+b) := by
  simpa [Quiet, Matrix.mulVec_add, ha, hb] using congrArg₂ (· + ·) ha hb

theorem normalize {n k g : ℕ} (tag : Cell n → Option (Fin k))
    (pin : Fin g → Fin k) (G : Fin g → Board n) (hG : ∀ i, Quiet (G i))
    (hpin : ∀ i j c, tag c = some (pin j) → G i c = if i = j then 1 else 0)
    (a : Board n) :
    ∃ q : Board n, Quiet q ∧ ∀ i, 0 ≤ imbalance tag (a + q) (pin i) := by
  let v : Fin g → ZMod 2 := fun i => if imbalance tag a (pin i) < 0 then 1 else 0
  let q : Board n := ∑ i, v i • G i
  refine ⟨q, ?_, ?_⟩
  · change (toggleMatrix n).mulVec (∑ i, v i • G i) = 0
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, show ∀ i, (toggleMatrix n).mulVec (G i) = 0 from hG, smul_zero, Finset.sum_const_zero]
  · intro j
    have eqv {c : Cell n} (hc : c ∈ fiber tag (pin j)) : q c = v j := by
      have hpc : tag c = some (pin j) := (Finset.mem_filter.mp hc).2
      simp [q, Finset.sum_apply, hpin _ _ _ hpc, smul_eq_mul, mul_ite]
    have hi : imbalance tag (a+q) (pin j) = imbalance tag a (pin j) * phase (v j) := by
      unfold imbalance
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      simp [spin_translate, eqv hc]
    rw [hi]
    by_cases h : imbalance tag a (pin j) < 0
    · simpa [v,h,phase] using (le_of_lt h)
    · simpa [v,h,phase] using (le_of_not_gt h)

def roundedUpper (m h : ℤ) : ℤ := min m h - (min m h - m) % 2

def roundedLower (m h : ℤ) (pinned : Bool) : ℤ :=
  if pinned then max 1 (-roundedUpper m h) else -roundedUpper m h

theorem in_box {m h x : ℤ} {pinned : Bool} (hm : -m ≤ x ∧ x ≤ m)
    (hh : -h ≤ x ∧ x ≤ h) (hp : x % 2 = m % 2)
    (hpos : pinned = true → 0 < x) :
    roundedLower m h pinned ≤ x ∧ x ≤ roundedUpper m h := by
  simp only [roundedLower, roundedUpper]
  cases pinned <;> simp_all <;> omega

/- If the normalized integer row system is infeasible, every solvable board
has a press pattern of weight at most K. The finite numerical hypotheses
describe only the chosen quiet generators, projected columns and sign table. -/
theorem worstCost_le {n r k t g K : ℕ} (hr : 0 < r) (ht : 0 < t)
    (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (q : Fin r → Fin t → Board n) (hq : ∀ s u, Quiet (q s u))
    (sig : Fin r → Fin k → ℤ) (h : ℤ)
    (hsize : (n:ℤ)^2 + fixed.card - 2*(K+1:ℤ) ≤ h)
    (htable : ∀ s c, ∑ u, phase (q s u c) =
        (t:ℤ) * (selectedSign sig s (tag c) + if c ∈ fixed then 1 else 0))
    (hsign : ∀ s j, sig s j = 1 ∨ sig s j = -1)
    (hmean : ∀ j, ∑ s, sig s j = 0)
    (horth : ∀ i j, ∑ s, sig s i * sig s j = if i = j then r else 0)
    (pin : Fin g → Fin k) (G : Fin g → Board n) (hG : ∀ i, Quiet (G i))
    (hpin : ∀ i j c, tag c = some (pin j) → G i c = if i = j then 1 else 0)
    (m : Fin k → ℤ) (hm : ∀ j, m j = (fiber tag j).card)
    (pinned : Fin k → Bool) (hmarked : ∀ j, pinned j = true → ∃ i, pin i = j)
    (hodd : ∀ j, pinned j = true → m j % 2 = 1)
    (infeasible : ∀ x : Fin k → ℤ,
      (∀ j, roundedLower (m j) h (pinned j) ≤ x j ∧ x j ≤ roundedUpper (m j) h) →
      (∀ j, x j % 2 = m j % 2) → ¬ ∀ s, -h ≤ ∑ j, sig s j * x j) :
    worstCost n ≤ K := by
  apply worstCost_le_of_quiet
  intro a
  by_contra! bad
  obtain ⟨u, hu, hpos⟩ := normalize tag pin G hG hpin a
  let x := imbalance tag (a+u)
  have rows : ∀ s, -h ≤ ∑ j, sig s j * x j := by
    apply rows_of_weight ht (a+u) q tag fixed sig h hsize _ htable
    intro s v
    simpa only [add_assoc] using bad (u + q s v) (quiet_add hu (hq s v))
  have bounds (j : Fin k) : -m j ≤ x j ∧ x j ≤ m j ∧ x j % 2 = m j % 2 := by
    rw [hm j]
    exact imbalance_bounds tag (a+u) j
  apply infeasible x _ (fun j => (bounds j).2.2) rows
  intro j
  apply in_box ⟨(bounds j).1,(bounds j).2.1⟩ (column_clip hr sig h x rows hsign hmean horth j)
    (bounds j).2.2
  intro hj
  obtain ⟨i, hi⟩ := hmarked j hj
  have hp : 0 ≤ x j := hi ▸ hpos i
  have h1 := hodd j hj
  have h2 := (bounds j).2.2
  omega

end LightsOutBridge.Walsh

end

section

namespace LightsOutBridge.Walsh

open OMA.S_oeis_a353071
open scoped BigOperators

theorem phase_translate (a q : ZMod 2) : phase (a + q) = phase a * phase q := by
  rcases binary_cases a with rfl | rfl <;> rcases binary_cases q with rfl | rfl <;> decide

def maskSign (m s : ℕ) : ℤ := if m.testBit s then -1 else 1

theorem mask_phase (m s : ℕ) : phase (bitAt m s) = maskSign m s := by
  cases h : m.testBit s <;> simp [maskSign,phase,bitAt,h]

theorem mask_mul (a b s : ℕ) : maskSign a s * maskSign b s = maskSign (a ^^^ b) s := by
  rw [← mask_phase, ← mask_phase, ← phase_translate, ← bitAt_xor, mask_phase]

theorem quiet_by_xor {n : ℕ} (b : Cell n → ℕ)
    (hb : ∀ c, xorFold (neighbors c) b = 0) (s : ℕ) : Quiet (fun c => bitAt (b c) s) := by
  funext c
  rw [mulVec_apply_neighbors, ← bitAt_fold, hb]
  simp [bitAt]

def splitBoard {n : ℕ} (b e : Cell n → ℕ) (s t : ℕ) : Board n :=
  fun c => bitAt (b c) s + bitAt (e c) t

theorem split_quiet {n : ℕ} (b e : Cell n → ℕ) (s u : ℕ)
    (hb : ∀ c, xorFold (neighbors c) b = 0) (he : ∀ c, xorFold (neighbors c) e = 0) :
    Quiet (splitBoard b e s u) := quiet_add (quiet_by_xor b hb s) (quiet_by_xor e he u)

theorem split_table {n r t k : ℕ} (b e : Cell n → ℕ) (neg : Fin k → ℕ)
    (tag : Cell n → Option (Fin k)) (fixed : Finset (Cell n))
    (ha : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed)
    (hf : ∀ c ∈ fixed, b c = 0 ∧ e c = 0)
    (he : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin t, maskSign (e c) u.val = 0)
    (s : Fin r) (c : Cell n) :
    ∑ u : Fin t, phase (splitBoard b e s.val u.val c) =
      (t:ℤ)*(selectedSign (fun (i : Fin r) j => maskSign (neg j) i.val) s (tag c) +
        if c ∈ fixed then 1 else 0) := by
  simp_rw [splitBoard, phase_translate, mask_phase, ← Finset.mul_sum]
  cases h : tag c with
  | none =>
    by_cases hfixed : c ∈ fixed
    · obtain ⟨hb, hh⟩ := hf c hfixed
      simp [hb,hh,maskSign,hfixed,selectedSign]
    · simp [hfixed, selectedSign, he c h hfixed]
  | some j =>
    obtain ⟨hb,hh,hf'⟩ := ha c j h
    simp [hb,hh,maskSign,hf',selectedSign,mul_comm]

theorem pin_table {n k g : ℕ} (b : Cell n → ℕ) (neg : Fin k → ℕ)
    (tag : Cell n → Option (Fin k)) (pin : Fin g → Fin k) (shift : Fin g → ℕ)
    (ha : ∀ c j, tag c = some j → b c = neg j)
    (hp : ∀ i j, bitAt (neg (pin j)) (shift i) = if i = j then 1 else 0) :
    ∀ i j c, tag c = some (pin j) → bitAt (b c) (shift i) = if i = j then 1 else 0 := by
  intro i j c h
  rw [ha c (pin j) h, hp]

/- All signed scalar products are values of a single precomputed character-mean table. -/
theorem sign_tables {r k u : ℕ} (neg : Fin k → ℕ)
    (all : Fin u → ℕ) (mean : Fin u → ℤ)
    (hmean : ∀ i, ∑ s : Fin r, maskSign (all i) s.val = mean i)
    (i₁ : Fin k → Fin u) (i₂ : Fin k → Fin k → Fin u)
    (h₁ : ∀ j, neg j = all (i₁ j) ∧ mean (i₁ j) = 0)
    (h₂ : ∀ i j, neg i ^^^ neg j = all (i₂ i j) ∧
      mean (i₂ i j) = if i = j then r else 0) :
    (∀ j, ∑ s : Fin r, maskSign (neg j) s.val = 0) ∧
    (∀ i j, ∑ s : Fin r, maskSign (neg i) s.val * maskSign (neg j) s.val =
      if i = j then r else 0) := by
  constructor
  · intro j
    rw [(h₁ j).1, hmean, (h₁ j).2]
  · intro i j
    simp_rw [mask_mul]
    rw [(h₂ i j).1, hmean, (h₂ i j).2]

end LightsOutBridge.Walsh

end

section

namespace LightsOutBridge.Walsh

namespace H1
def masks : Array ℕ := #[0x0]
def mask (s : Fin 1) : ℕ := masks[s.val]!
def mean (s : Fin 1) : ℤ := if s = 0 then 1 else 0
end H1

namespace H4
def masks : Array ℕ := #[0x0, 0xa, 0xc, 0x6]
def mask (s : Fin 4) : ℕ := masks[s.val]!
def mean (s : Fin 4) : ℤ := if s = 0 then 4 else 0
end H4

namespace H16
def masks : Array ℕ := #[0x0, 0xaaaa, 0xcccc, 0x6666, 0xf0f0, 0x5a5a, 0x3c3c, 0x9696, 0xff00, 0x55aa, 0x33cc, 0x9966, 0xff0, 0xa55a, 0xc33c, 0x6996]
def mask (s : Fin 16) : ℕ := masks[s.val]!
def mean (s : Fin 16) : ℤ := if s = 0 then 16 else 0
end H16

namespace H256
def masks : Array ℕ := #[0x0, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0x6666666666666666666666666666666666666666666666666666666666666666, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a, 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c, 0x9696969696969696969696969696969696969696969696969696969696969696, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0x55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa, 0x33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc, 0x9966996699669966996699669966996699669966996699669966996699669966, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0, 0xa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55a, 0xc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33c, 0x6996699669966996699669966996699669966996699669966996699669966996, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0x5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa, 0x3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc, 0x9999666699996666999966669999666699996666999966669999666699996666, 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f0, 0xa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5a, 0xc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3c, 0x6969969669699696696996966969969669699696696996966969969669699696, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00, 0xaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aa, 0xcc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cc, 0x6699996666999966669999666699996666999966669999666699996666999966, 0xf00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0, 0x5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a, 0x3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c, 0x9669699696696996966969969669699696696996966969969669699696696996, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0x55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa, 0x33333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc, 0x9999999966666666999999996666666699999999666666669999999966666666, 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0, 0xa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5a, 0xc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3c, 0x6969696996969696696969699696969669696969969696966969696996969696, 0xff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff00, 0xaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aa, 0xcc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cc, 0x6699669999669966669966999966996666996699996699666699669999669966, 0xf00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0, 0x5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a, 0x3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c, 0x9669966969966996966996696996699696699669699669969669966969966996, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000, 0xaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaa, 0xcccc33333333cccccccc33333333cccccccc33333333cccccccc33333333cccc, 0x6666999999996666666699999999666666669999999966666666999999996666, 0xf0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0, 0x5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a, 0x3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c, 0x9696696969699696969669696969969696966969696996969696696969699696, 0xff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00, 0x55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa, 0x33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc, 0x9966669966999966996666996699996699666699669999669966669966999966, 0xff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff0, 0xa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55a, 0xc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33c, 0x6996966996696996699696699669699669969669966969966996966996696996, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0x5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa, 0x3333333333333333cccccccccccccccc3333333333333333cccccccccccccccc, 0x9999999999999999666666666666666699999999999999996666666666666666, 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0, 0xa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a, 0xc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c, 0x6969696969696969969696969696969669696969696969699696969696969696, 0xff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff00, 0xaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aa55aa55aa, 0xcc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc33cc33cc, 0x6699669966996699996699669966996666996699669966999966996699669966, 0xf00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff00ff00ff0, 0x5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55aa55aa55a, 0x3cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c, 0x9669966996699669699669966996699696699669966996696996699669966996, 0xffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000, 0xaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaa5555aaaa, 0xcccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc3333cccc, 0x6666999966669999999966669999666666669999666699999999666699996666, 0xf0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f0, 0x5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a, 0x3c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c, 0x9696696996966969696996966969969696966969969669696969969669699696, 0xff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff0000ffff00, 0x55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aaaa5555aa, 0x33cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333cccc3333cc, 0x9966669999666699669999666699996699666699996666996699996666999966, 0xff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff0, 0xa55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55a, 0xc33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33c, 0x6996966969969669966969969669699669969669699696699669699696696996, 0xffffffffffffffff0000000000000000ffffffffffffffff00000000, 0xaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaa, 0xcccccccc3333333333333333cccccccccccccccc3333333333333333cccccccc, 0x6666666699999999999999996666666666666666999999999999999966666666, 0xf0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0, 0x5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a, 0x3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c, 0x9696969669696969696969699696969696969696696969696969696996969696, 0xff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff00, 0x55aa55aaaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aa, 0x33cc33cccc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc, 0x9966996666996699669966999966996699669966669966996699669999669966, 0xff00ff0f00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff0, 0xa55aa55a5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55a, 0xc33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33c, 0x6996699696699669966996696996699669966996966996699669966969966996, 0xffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000, 0x5555aaaaaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaa, 0x3333cccccccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc, 0x9999666666669999666699999999666699996666666699996666999999996666, 0xf0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f0, 0xa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5a, 0xc3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3c, 0x6969969696966969969669696969969669699696969669699696696969699696, 0xffff00ff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff00, 0xaa5555aa55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aa, 0xcc3333cc33cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333cc, 0x6699996699666699996666996699996666999966996666999966669966999966, 0xf00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff0, 0x5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55a, 0x3cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c, 0x9669699669969669699696699669699696696996699696696996966996696996, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000, 0x55555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x33333333333333333333333333333333cccccccccccccccccccccccccccccccc, 0x9999999999999999999999999999999966666666666666666666666666666666, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a, 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c, 0x6969696969696969696969696969696996969696969696969696969696969696, 0xff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff00, 0xaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aa, 0xcc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc33cc33cc33cc33cc, 0x6699669966996699669966996699669999669966996699669966996699669966, 0xf00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff00ff00ff00ff00ff0, 0x5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55aa55aa55aa55aa55a, 0x3cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33cc33cc33cc33cc33c, 0x9669966996699669966996699669966969966996699669966996699669966996, 0xffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000, 0xaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaa5555aaaa5555aaaa, 0xcccc3333cccc3333cccc3333cccc33333333cccc3333cccc3333cccc3333cccc, 0x6666999966669999666699996666999999996666999966669999666699996666, 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0ff0f0, 0x5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5aa5a55a5aa5a55a5a, 0x3c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3cc3c33c3cc3c33c3c, 0x9696696996966969969669699696696969699696696996966969969669699696, 0xff0000ffff0000ffff0000ffff0000ff00ffff0000ffff0000ffff0000ffff00, 0x55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aaaa5555aaaa5555aa, 0x33cccc3333cccc3333cccc3333cccc33cc3333cccc3333cccc3333cccc3333cc, 0x9966669999666699996666999966669966999966669999666699996666999966, 0xff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff0f00f0ff0f00f0ff0, 0xa55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55a5aa5a55a5aa5a55a, 0xc33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c3cc3c33c3cc3c33c, 0x6996966969969669699696696996966996696996966969969669699696696996, 0xffffffff00000000ffffffffffffffff00000000ffffffff00000000, 0xaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaa55555555aaaaaaaa, 0xcccccccc33333333cccccccc3333333333333333cccccccc33333333cccccccc, 0x6666666699999999666666669999999999999999666666669999999966666666, 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0, 0x5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a, 0x3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3cc3c3c3c33c3c3c3c, 0x9696969669696969969696966969696969696969969696966969696996969696, 0xff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff00, 0x55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aaaa55aa5555aa55aa, 0x33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc, 0x9966996666996699996699666699669966996699996699666699669999669966, 0xff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff0f00ff00f0ff00ff0, 0xa55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55a5aa55aa5a55aa55a, 0xc33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c3cc33cc3c33cc33c, 0x6996699696699669699669969669966996699669699669969669966969966996, 0xffff00000000ffffffff00000000ffff0000ffffffff00000000ffffffff0000, 0x5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaaaaaa55555555aaaa, 0x3333cccccccc33333333cccccccc3333cccc33333333cccccccc33333333cccc, 0x9999666666669999999966666666999966669999999966666666999999996666, 0xf0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f0f0f00f0f0f0ff0f0, 0xa5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5a5a5aa5a5a5a55a5a, 0xc3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c3c3cc3c3c3c33c3c, 0x6969969696966969696996969696696996966969696996969696696969699696, 0xffff00ff0000ff00ffff00ff0000ffff0000ff00ffff00ff0000ff00ffff00, 0xaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aa55aaaa55aa5555aa, 0xcc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc33cccc33cc3333cc, 0x6699996699666699669999669966669999666699669999669966669966999966, 0xf00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff00ff0f00ff00f0ff0, 0x5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55aa55a5aa55aa5a55a, 0x3cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33cc33c3cc33cc3c33c, 0x9669699669969669966969966996966969969669966969966996966996696996, 0xffffffffffffffffffffffffffffffff0000000000000000, 0xaaaaaaaaaaaaaaaa55555555555555555555555555555555aaaaaaaaaaaaaaaa, 0xcccccccccccccccc33333333333333333333333333333333cccccccccccccccc, 0x6666666666666666999999999999999999999999999999996666666666666666, 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0, 0x5a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a, 0x3c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c, 0x9696969696969696696969696969696969696969696969699696969696969696, 0xff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00, 0x55aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa, 0x33cc33cc33cc33cccc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc, 0x9966996699669966669966996699669966996699669966999966996699669966, 0xff00ff00ff00ff0f00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff0, 0xa55aa55aa55aa55a5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55a, 0xc33cc33cc33cc33c3cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33c, 0x6996699669966996966996699669966996699669966996696996699669966996, 0xffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff0000, 0x5555aaaa5555aaaaaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaa, 0x3333cccc3333cccccccc3333cccc3333cccc3333cccc33333333cccc3333cccc, 0x9999666699996666666699996666999966669999666699999999666699996666, 0xf0ff0f00f0ff0f0f0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f0, 0xa5a55a5aa5a55a5a5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5a, 0xc3c33c3cc3c33c3c3c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3c, 0x6969969669699696969669699696696996966969969669696969969669699696, 0xffff0000ffff00ff0000ffff0000ffff0000ffff0000ff00ffff0000ffff00, 0xaa5555aaaa5555aa55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aa, 0xcc3333cccc3333cc33cccc3333cccc3333cccc3333cccc33cc3333cccc3333cc, 0x6699996666999966996666999966669999666699996666996699996666999966, 0xf00f0ff0f00f0ff00ff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff0, 0x5aa5a55a5aa5a55aa55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55a, 0x3cc3c33c3cc3c33cc33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c, 0x9669699696696996699696696996966969969669699696699669699696696996, 0xffffffff0000000000000000ffffffff00000000ffffffffffffffff00000000, 0x55555555aaaaaaaaaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaa, 0x33333333cccccccccccccccc33333333cccccccc3333333333333333cccccccc, 0x9999999966666666666666669999999966666666999999999999999966666666, 0xf0f0f0ff0f0f0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0, 0xa5a5a5a55a5a5a5a5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a, 0xc3c3c3c33c3c3c3c3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c, 0x6969696996969696969696966969696996969696696969696969696996969696, 0xff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff00, 0xaa55aa5555aa55aa55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aa, 0xcc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cc, 0x6699669999669966996699666699669999669966669966996699669999669966, 0xf00ff00f0ff00ff00ff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff0, 0x5aa55aa5a55aa55aa55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55a, 0x3cc33cc3c33cc33cc33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c, 0x9669966969966996699669969669966969966996966996699669966969966996, 0xffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff0000, 0xaaaa55555555aaaa5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaa, 0xcccc33333333cccc3333cccccccc33333333cccccccc3333cccc33333333cccc, 0x6666999999996666999966666666999999996666666699996666999999996666, 0xf0f00f0f0f0ff0f00f0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f0, 0x5a5aa5a5a5a55a5aa5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5a, 0x3c3cc3c3c3c33c3cc3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c, 0x9696696969699696696996969696696969699696969669699696696969699696, 0xff0000ff00ffff0000ffff00ff0000ff00ffff00ff0000ffff0000ff00ffff00, 0x55aaaa55aa5555aaaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aa, 0x33cccc33cc3333cccc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc, 0x9966669966999966669999669966669966999966996666999966669966999966, 0xff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff0, 0xa55a5aa55aa5a55a5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55a, 0xc33c3cc33cc3c33c3cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33c, 0x6996966996696996966969966996966996696996699696696996966996696996]
def mask (s : Fin 256) : ℕ := masks[s.val]!
def mean (s : Fin 256) : ℤ := if s = 0 then 256 else 0
end H256
end LightsOutBridge.Walsh

namespace LightsOutBridge.Walsh
def packedCharacterWord256 : ℕ := 0x6996966996696996966969966996966996696996699696696996966996696996c33c3cc33cc3c33c3cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33ca55a5aa55aa5a55a5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55a0ff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff0996666996699996666999966996666996699996699666699996666996699996633cccc33cc3333cccc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc55aaaa55aa5555aaaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aaff0000ff00ffff0000ffff00ff0000ff00ffff00ff0000ffff0000ff00ffff0096966969696996966969969696966969696996969696696996966969696996963c3cc3c3c3c33c3cc3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c5a5aa5a5a5a55a5aa5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5af0f00f0f0f0ff0f00f0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f06666999999996666999966666666999999996666666699996666999999996666cccc33333333cccc3333cccccccc33333333cccccccc3333cccc33333333ccccaaaa55555555aaaa5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaa0000ffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff000096699669699669966996699696699669699669969669966996699669699669963cc33cc3c33cc33cc33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c5aa55aa5a55aa55aa55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55af00ff00f0ff00ff00ff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff06699669999669966996699666699669999669966669966996699669999669966cc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33ccaa55aa5555aa55aa55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aa00ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff006969696996969696969696966969696996969696696969696969696996969696c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3ca5a5a5a55a5a5a5a5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0999999996666666666666666999999996666666699999999999999996666666633333333cccccccccccccccc33333333cccccccc3333333333333333cccccccc55555555aaaaaaaaaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaaffffffff0000000000000000ffffffff00000000ffffffffffffffff0000000096696996966969966996966969969669699696696996966996696996966969963cc3c33c3cc3c33cc33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c5aa5a55a5aa5a55aa55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55af00f0ff0f00f0ff00ff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff06699996666999966996666999966669999666699996666996699996666999966cc3333cccc3333cc33cccc3333cccc3333cccc3333cccc33cc3333cccc3333ccaa5555aaaa5555aa55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aa00ffff0000ffff00ff0000ffff0000ffff0000ffff0000ff00ffff0000ffff006969969669699696969669699696696996966969969669696969969669699696c3c33c3cc3c33c3c3c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3ca5a55a5aa5a55a5a5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5a0f0ff0f00f0ff0f0f0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f099996666999966666666999966669999666699996666999999996666999966663333cccc3333cccccccc3333cccc3333cccc3333cccc33333333cccc3333cccc5555aaaa5555aaaaaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaaffff0000ffff00000000ffff0000ffff0000ffff0000ffffffff0000ffff00006996699669966996966996699669966996699669966996696996699669966996c33cc33cc33cc33c3cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33ca55aa55aa55aa55a5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55a0ff00ff00ff00ff0f00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff0996699669966996666996699669966996699669966996699996699669966996633cc33cc33cc33cccc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc55aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aaff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff0096969696969696966969696969696969696969696969696996969696969696963c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c5a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5af0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f06666666666666666999999999999999999999999999999996666666666666666cccccccccccccccc33333333333333333333333333333333ccccccccccccccccaaaaaaaaaaaaaaaa55555555555555555555555555555555aaaaaaaaaaaaaaaa0000000000000000ffffffffffffffffffffffffffffffff000000000000000096696996699696699669699669969669699696699669699669969669966969963cc3c33cc33c3cc33cc3c33cc33c3cc3c33c3cc33cc3c33cc33c3cc33cc3c33c5aa5a55aa55a5aa55aa5a55aa55a5aa5a55a5aa55aa5a55aa55a5aa55aa5a55af00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff00ff0f00ff00f0ff06699996699666699669999669966669999666699669999669966669966999966cc3333cc33cccc33cc3333cc33cccc3333cccc33cc3333cc33cccc33cc3333ccaa5555aa55aaaa55aa5555aa55aaaa5555aaaa55aa5555aa55aaaa55aa5555aa00ffff00ff0000ff00ffff00ff0000ffff0000ff00ffff00ff0000ff00ffff006969969696966969696996969696696996966969696996969696696969699696c3c33c3c3c3cc3c3c3c33c3c3c3cc3c33c3cc3c3c3c33c3c3c3cc3c3c3c33c3ca5a55a5a5a5aa5a5a5a55a5a5a5aa5a55a5aa5a5a5a55a5a5a5aa5a5a5a55a5a0f0ff0f0f0f00f0f0f0ff0f0f0f00f0ff0f00f0f0f0ff0f0f0f00f0f0f0ff0f099996666666699999999666666669999666699999999666666669999999966663333cccccccc33333333cccccccc3333cccc33333333cccccccc33333333cccc5555aaaaaaaa55555555aaaaaaaa5555aaaa55555555aaaaaaaa55555555aaaaffff00000000ffffffff00000000ffff0000ffffffff00000000ffffffff00006996699696699669699669969669966996699669699669969669966969966996c33cc33c3cc33cc3c33cc33c3cc33cc33cc33cc3c33cc33c3cc33cc3c33cc33ca55aa55a5aa55aa5a55aa55a5aa55aa55aa55aa5a55aa55a5aa55aa5a55aa55a0ff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff0f00ff00f0ff00ff0996699666699669999669966669966996699669999669966669966999966996633cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc55aa55aaaa55aa5555aa55aaaa55aa55aa55aa5555aa55aaaa55aa5555aa55aaff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff0096969696696969699696969669696969696969699696969669696969969696963c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3cc3c3c3c33c3c3c3c5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5aa5a5a5a55a5a5a5af0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f06666666699999999666666669999999999999999666666669999999966666666cccccccc33333333cccccccc3333333333333333cccccccc33333333ccccccccaaaaaaaa55555555aaaaaaaa5555555555555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffffffffffff00000000ffffffff000000006996966969969669699696696996966996696996966969969669699696696996c33c3cc3c33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c3cc3c33c3cc3c33ca55a5aa5a55a5aa5a55a5aa5a55a5aa55aa5a55a5aa5a55a5aa5a55a5aa5a55a0ff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff0f00f0ff0f00f0ff0996666999966669999666699996666996699996666999966669999666699996633cccc3333cccc3333cccc3333cccc33cc3333cccc3333cccc3333cccc3333cc55aaaa5555aaaa5555aaaa5555aaaa55aa5555aaaa5555aaaa5555aaaa5555aaff0000ffff0000ffff0000ffff0000ff00ffff0000ffff0000ffff0000ffff0096966969969669699696696996966969696996966969969669699696696996963c3cc3c33c3cc3c33c3cc3c33c3cc3c3c3c33c3cc3c33c3cc3c33c3cc3c33c3c5a5aa5a55a5aa5a55a5aa5a55a5aa5a5a5a55a5aa5a55a5aa5a55a5aa5a55a5af0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0ff0f06666999966669999666699996666999999996666999966669999666699996666cccc3333cccc3333cccc3333cccc33333333cccc3333cccc3333cccc3333ccccaaaa5555aaaa5555aaaa5555aaaa55555555aaaa5555aaaa5555aaaa5555aaaa0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff000096699669966996699669966996699669699669966996699669966996699669963cc33cc33cc33cc33cc33cc33cc33cc3c33cc33cc33cc33cc33cc33cc33cc33c5aa55aa55aa55aa55aa55aa55aa55aa5a55aa55aa55aa55aa55aa55aa55aa55af00ff00ff00ff00ff00ff00ff00ff00f0ff00ff00ff00ff00ff00ff00ff00ff06699669966996699669966996699669999669966996699669966996699669966cc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc33cc33cc33cc33ccaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aa00ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff006969696969696969696969696969696996969696969696969696969696969696c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ca5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0999999999999999999999999999999996666666666666666666666666666666633333333333333333333333333333333cccccccccccccccccccccccccccccccc55555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffff0000000000000000000000000000000096696996699696696996966996696996966969966996966969969669966969963cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55af00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff06699996699666699996666996699996666999966996666999966669966999966cc3333cc33cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333ccaa5555aa55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aa00ffff00ff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff006969969696966969969669696969969669699696969669699696696969699696c3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3ca5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5a0f0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f099996666666699996666999999996666999966666666999966669999999966663333cccccccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc5555aaaaaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaaffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff00006996699696699669966996696996699669966996966996699669966969966996c33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33ca55aa55a5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55a0ff00ff0f00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff0996699666699669966996699996699669966996666996699669966999966996633cc33cccc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc55aa55aaaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aaff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff0096969696696969696969696996969696969696966969696969696969969696963c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5af0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f06666666699999999999999996666666666666666999999999999999966666666cccccccc3333333333333333cccccccccccccccc3333333333333333ccccccccaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaa00000000ffffffffffffffff0000000000000000ffffffffffffffff000000006996966969969669966969969669699669969669699696699669699696696996c33c3cc3c33c3cc33cc3c33c3cc3c33cc33c3cc3c33c3cc33cc3c33c3cc3c33ca55a5aa5a55a5aa55aa5a55a5aa5a55aa55a5aa5a55a5aa55aa5a55a5aa5a55a0ff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff0996666999966669966999966669999669966669999666699669999666699996633cccc3333cccc33cc3333cccc3333cc33cccc3333cccc33cc3333cccc3333cc55aaaa5555aaaa55aa5555aaaa5555aa55aaaa5555aaaa55aa5555aaaa5555aaff0000ffff0000ff00ffff0000ffff00ff0000ffff0000ff00ffff0000ffff0096966969969669696969969669699696969669699696696969699696696996963c3cc3c33c3cc3c3c3c33c3cc3c33c3c3c3cc3c33c3cc3c3c3c33c3cc3c33c3c5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5af0f00f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f00f0f0f0ff0f00f0ff0f06666999966669999999966669999666666669999666699999999666699996666cccc3333cccc33333333cccc3333cccccccc3333cccc33333333cccc3333ccccaaaa5555aaaa55555555aaaa5555aaaaaaaa5555aaaa55555555aaaa5555aaaa0000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff000096699669966996696996699669966996966996699669966969966996699669963cc33cc33cc33cc3c33cc33cc33cc33c3cc33cc33cc33cc3c33cc33cc33cc33c5aa55aa55aa55aa5a55aa55aa55aa55a5aa55aa55aa55aa5a55aa55aa55aa55af00ff00ff00ff00f0ff00ff00ff00ff0f00ff00ff00ff00f0ff00ff00ff00ff06699669966996699996699669966996666996699669966999966996699669966cc33cc33cc33cc3333cc33cc33cc33cccc33cc33cc33cc3333cc33cc33cc33ccaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa5555aa55aa55aa55aa00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff006969696969696969969696969696969669696969696969699696969696969696c3c3c3c3c3c3c3c33c3c3c3c3c3c3c3cc3c3c3c3c3c3c3c33c3c3c3c3c3c3c3ca5a5a5a5a5a5a5a55a5a5a5a5a5a5a5aa5a5a5a5a5a5a5a55a5a5a5a5a5a5a5a0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f099999999999999996666666666666666999999999999999966666666666666663333333333333333cccccccccccccccc3333333333333333cccccccccccccccc5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffffffffffff00000000000000006996966996696996699696699669699669969669966969966996966996696996c33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33ca55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55a0ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff0996666996699996699666699669999669966669966999966996666996699996633cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aaff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff0096966969696996969696696969699696969669696969969696966969696996963c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5af0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f06666999999996666666699999999666666669999999966666666999999996666cccc33333333cccccccc33333333cccccccc33333333cccccccc33333333ccccaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaa0000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000096699669699669969669966969966996966996696996699696699669699669963cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c3cc33cc3c33cc33c5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55a5aa55aa5a55aa55af00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff06699669999669966669966999966996666996699996699666699669999669966cc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33cccc33cc3333cc33ccaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aaaa55aa5555aa55aa00ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff006969696996969696696969699696969669696969969696966969696996969696c3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3ca5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5aa5a5a5a55a5a5a5a0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0999999996666666699999999666666669999999966666666999999996666666633333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000096696996966969969669699696696996966969969669699696696996966969963cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55af00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff06699996666999966669999666699996666999966669999666699996666999966cc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333ccaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aa00ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff006969969669699696696996966969969669699696696996966969969669699696c3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3ca5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5aa5a55a5a0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f099996666999966669999666699996666999966669999666699996666999966663333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaaffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00006996699669966996699669966996699669966996699669966996699669966996c33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33ca55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55a0ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0996699669966996699669966996699669966996699669966996699669966996633cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0096969696969696969696969696969696969696969696969696969696969696963c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5af0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f06666666666666666666666666666666666666666666666666666666666666666ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000
end LightsOutBridge.Walsh

end

section

namespace LightsOutBridge.Walsh.H16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem means : ∀ j, ∑ s : Fin 16, maskSign (mask j) s.val = mean j := by decide
end LightsOutBridge.Walsh.H16

end

section

namespace LightsOutBridge.Walsh.Grid4
open OMA.S_oeis_a353071
open LightsOutBounds.N4



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0x6de9b5a78964a215
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (4 * i)) &&& 0xf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0x4ab7938567428103
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (4 * i)) &&& 0xf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0xc88
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (3 * i)) &&& 0x7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 4) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 4) : Option (Fin 12) :=
  let v := tags (cellId c)
  if h : v < 12 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 4) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 12) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row16Word : ℕ := 0x6996c33ca55a0ff0996633cc55aaff0096963c3c5a5af0f06666ccccaaaa0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row16 (i : ℕ) : ℕ := (row16Word >>> (16 * i)) &&& 0xffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1Word : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1 (i : ℕ) : ℕ := (row1Word >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 4) : ℕ := row16 (code c % 16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 4) : ℕ := row1 ((code c / 16) % 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 4) : Fin 12 := Fin.ofNat 12 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 4) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 12) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 12) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 1, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 1, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 16, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 16, signs s i * signs s j = ((if i=j then 16 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H16.mask H16.mean H16.means
    (fun j => Fin.ofNat 16 columns[j.val]!)
    (fun i j => Fin.ofNat 16 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 0 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 4) : (∑ c : Fin 4, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

end LightsOutBridge.Walsh.Grid4

end

section

namespace LightsOutBridge.Walsh.H256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem means : ∀ j, ∑ s : Fin 256, maskSign (mask j) s.val = mean j := by decide
end LightsOutBridge.Walsh.H256

end

section

namespace LightsOutBridge.Walsh.Grid9
open OMA.S_oeis_a353071
open LightsOutBounds.N9



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0x8e679bd29fb49d6e17e9722ed6f9b647e47915d211d306bc88b48a2ea43e129084c752479f66996f006f99669fd7c4aee490725732be8cdb17b506da8ebd138084d740f920be1210880804db9fbd020111
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (8 * i)) &&& 0xff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0x1e521ba39a254ad57330da8434609b86bc3a5b99c3243877dab514234e05b75a04e3c6c9747d748daddcca9c3c9ea8865ac4fd8bac715b102ce3a81006
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0xcbd6520820
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (5 * i)) &&& 0x1f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 9) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 9) : Option (Fin 55) :=
  let v := tags (cellId c)
  if h : v < 55 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 9) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 55) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256Word : ℕ := LightsOutBridge.Walsh.packedCharacterWord256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256 (i : ℕ) : ℕ := (row256Word >>> (256 * i)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1Word : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1 (i : ℕ) : ℕ := (row1Word >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 9) : ℕ := row256 (code c % 256)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 9) : ℕ := row1 ((code c / 256) % 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 8) : Fin 55 := Fin.ofNat 55 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 8) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 55) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 55) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 1, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 1, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 256, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 256, signs s i * signs s j = ((if i=j then 256 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H256.mask H256.mean H256.means
    (fun j => Fin.ofNat 256 columns[j.val]!)
    (fun i j => Fin.ofNat 256 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 1 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 9) : (∑ c : Fin 9, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

end LightsOutBridge.Walsh.Grid9

end

section

namespace LightsOutBridge.Walsh.Grid16
open OMA.S_oeis_a353071
open LightsOutBounds.N16



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0xf4fe4e9bc55d1c4a5238baa3d9727f2f0a442b1003840b0420d021c008d42250ba9b31a352d19765a6e98b4ac58cd95d2b5422d0239028500a1409c40b442ad4c5c69772314a7f17e8fe528c4ee963a328c001042a940ad00b502954208003142d2f525d8bfe31c6638c7fd1ba4af4b42a90218002d0034422c00b400184095497b463fed92fa6a3c565f49b7fc62de909d008c40a8029842194015023100b904e657f38978c8b2ff4d131e91cfea67222842a14291001d42b80089428542144e8e9c52fbab44ed18b722d5df4a397172340294408502ac003540a10229402c48ba3e84aa6c6f4381c2f63655217c5d10b80284022c4201008042344021401d0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (8 * i)) &&& 0xff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0xebb6ebc9f2da757becde28d51994c80a51c333437013639cbeb5ac775aa1b7999aca7ddf4de3b43e841c1891711d94b6cb3aa259a8cae3b7676f982c4300034a91b41dc45e32408951575f9bb5b38278f5bdaeae4a83640740993b01d802515eaae83bdd5b6cca1eab8f35391741311a446536901c3c81e86e18d7aa7995eb55b92fbb623a54894480364e412941e359e39c95bee6f59a251feaca8a3d845911c4b009e1883a90719ace1ab73e972d582174acb51e44183b13081033d9049034
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0x918308103040
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 16) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 16) : Option (Fin 60) :=
  let v := tags (cellId c)
  if h : v < 60 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 16) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 60) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256Word : ℕ := LightsOutBridge.Walsh.packedCharacterWord256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256 (i : ℕ) : ℕ := (row256Word >>> (256 * i)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1Word : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1 (i : ℕ) : ℕ := (row1Word >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 16) : ℕ := row256 (code c % 256)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 16) : ℕ := row1 ((code c / 256) % 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 8) : Fin 60 := Fin.ofNat 60 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 8) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 60) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 60) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 1, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 1, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 256, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 256, signs s i * signs s j = ((if i=j then 256 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H256.mask H256.mean H256.means
    (fun j => Fin.ofNat 256 columns[j.val]!)
    (fun i j => Fin.ofNat 256 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (1 * i)) &&& 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 0 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 16) : (∑ c : Fin 16, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

end LightsOutBridge.Walsh.Grid16

end

section

namespace LightsOutBridge.Walsh.Grid29
open OMA.S_oeis_a353071
open LightsOutBounds.N29



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codesWord : ℕ := 0x360646bf6075504b2064a9f4039f24b2044a55607bf2476040260647bf2075544a2064b9fbc44eabc6bb1867a802d834008342da8067b186babc4ebc400bc44eabc6bb1867a802d835df6043560d9f04dca448bf401bf049ca44c9f60d35205df400df6053520d9f44cca449bfabc25a6042b24219ac4aa8000a804a9ac21b2442a6025abc00abc25a6042b24219ac4aa835564eca64335243ca64e554035524fca64235643ca24f554025564fca24335642ca64f551a4291442d3f04e2884619800198462884e3f02d144291a4001a4291442d3f04e2884619b1560a9f443aa20360446754037504760602aa4439f20b154021560b9f043aa6026044775bf82197008b180494c42808008084294c04b180897021bf800bf82197008b180494c42809ca404ea609600457540835401350097544460609ea005ca400ca405ea2096044475409358d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d7ff406df60b550474040a004030000b404465560bdf007ff402ff407df20b554464040b0032c211a4083cc04198420dc000dc42198043cc081a42132c0032c211a4083cc04198420df1560a9f443aa20360446754037504760602aa4439f20b154021560b9f043aa6026044775970299902db244ea5c4694c0094c46a5c4eb242d9902997000970299902db244ea5c4694d6064cff64100241ff64c604016024dff64000641ff24d604006064dff24100640ff64d60abc25a6042b24219ac4aa8000a804a9ac21b2442a6025abc00abc25a6042b24219ac4aa83ea6060060faa04fff44a8a4038a04bff44eaa60f00207ea402ea6070020faa44eff44b8a3104e2686b3cc672542d0e0000e02d254673cc6b2684e310003104e2686b3cc672542d0e360646bf6075504b2064a9f4039f24b2044a55607bf2476040260647bf2075544a2064b9f8d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d4008d5556448a6056004915648aa401aa24915448606058a24555400556458a2056044815649aabc44eabc6bb1867a802d834008342da8067b186babc4ebc400bc44eabc6bb1867a802d837ea6060060faa04fff44a8a4038a04bff44eaa60f00207ea402ea6070020faa44eff44b8a268252b4423f0211784a254002544a178213f0422b42526800268252b4423f0211784a2575564eca64335243ca64e554035524fca64235643ca24f554025564fca24335642ca64f55970299902db244ea5c4694c0094c46a5c4eb242d9902997000970299902db244ea5c4694d20608aa4419f201554444040140045556009f441aa2092040020609aa0419f6005544540bf82197008b180494c42808008084294c04b180897021bf800bf82197008b180494c4280bff406df60b550474040a004030000b404465560bdf007ff402ff407df20b554464040b00
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def codes (i : ℕ) : ℕ := (codesWord >>> (10 * i)) &&& 0x3ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tagsWord : ℕ := 0x37df7df71b7df7df79b7df7df7977df7df7837df7df7dd5dddddbdcddf7dcdddbddddd5df7dd5dddddbdcddf7dcedf71f7deedf71b7deadf7837df2df78b7df0df7dcbdd2dcadd4df7dd4dcadd2dcbdf7dcbdd2dcadd4df7df7df7937df7df79f7df7df79f7df7df7937df7df770c58dd55ad36b7693ad5d4d58c73770c58dd55ad36b7df7df77f7df7df7177df7df7877df7df7137df7df7dcadc3dc2dd2df7dd2dc2dc3dcadf7dcadc3dc2dd2df7df3df7177dcedf7077dd9df7037df0df7877ddedf7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7177df7df7077df7df7037df7df7877df7df7c4a703d026923f73d2682d0370ac77c4a703d026923f7df7df77f7df7df7177df7df7877df7df7137df7df7dccdcddd5dd3df7dd3dd5dcddccdf7dccdcddd5dd3df7df6df7937dd9df79f7df7df79f7dd9df7937df6df7dcbdd2dcadd4df7dd4dcadd2dcbdf7dcbdd2dcadd4df7df7df71f7df7df71b7df7df7837df7df78b7df7df7bd5a5dd1ba0d43740da1bd1da55bf7bd5a5dd1ba0d437df7df71b7df7df79b7df7df7977df7df7837df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7de3df71b7decdf79b7dd9df7977dd7df7837dc8df7dd5dddddbdcddf7dcdddbddddd5df7dd5dddddbdcddf7df7df71f7df7df71b7df7df7837df7df78b7df7df7a4bb52d4a614a37a1460ad52b4ba77a4bb52d4a614a37df7df7937df7df79f7df7df79f7df7df7937df7df7dccdcddd5dd3df7dd3dd5dcddccdf7dccdcddd5dd3df7decdf77f7dd1df7177deadf7877dc9df7137dd7df7dcadc3dc2dd2df7dd2dc2dc3dcadf7dcadc3dc2dd2df7df7df7177df7df7077df7df7037df7df7877df7df7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tags (i : ℕ) : ℕ := (tagsWord >>> (6 * i)) &&& 0x3f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pinsWord : ℕ := 0xfc52418820
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pins (i : ℕ) : ℕ := (pinsWord >>> (5 * i)) &&& 0x1f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def code (c : Cell 29) : ℕ := codes (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tag (c : Cell 29) : Option (Fin 55) :=
  let v := tags (cellId c)
  if h : v < 55 then some ⟨v,h⟩ else none
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixed : Finset (Cell 29) := Finset.univ.filter fun c => code c = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def neg (j : Fin 55) : ℕ := negMasks[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256Word : ℕ := LightsOutBridge.Walsh.packedCharacterWord256
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row256 (i : ℕ) : ℕ := (row256Word >>> (256 * i)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row4Word : ℕ := 0x6ca0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row4 (i : ℕ) : ℕ := (row4Word >>> (4 * i)) &&& 0xf

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b (c : Cell 29) : ℕ := row256 (code c % 256)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def e (c : Cell 29) : ℕ := row4 ((code c / 256) % 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pin (i : Fin 8) : Fin 55 := Fin.ofNat 55 (pins i.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shift (i : Fin 8) : ℕ := 2 ^ i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marked (j : Fin 55) : Bool := distinguished[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def m (j : Fin 55) : ℤ := counts[j.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_b : ∀ c, xorFold (neighbors c) b = 0 := by
  intro c
  rw [xor_neighbors_fast]
  exact (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ x : Cell 29, fastXor b x = 0) c
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quiet_e : ∀ c, xorFold (neighbors c) e = 0 := by
  intro c
  rw [xor_neighbors_fast]
  exact (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ x : Cell 29, fastXor e x = 0) c
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem active : ∀ c j, tag c = some j → b c = neg j ∧ e c = 0 ∧ c ∉ fixed := by
  have h : ∀ c, (tag c).all (fun j => decide (b c = neg j ∧ e c = 0 ∧ code c ≠ 0)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  intro c j hj
  specialize h c
  simpa [hj, fixed] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_data : ∀ c ∈ fixed, b c = 0 ∧ e c = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, code c = 0 → b c = 0 ∧ e c = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem remaining : ∀ c, tag c = none → c ∉ fixed → ∑ u : Fin 4, maskSign (e c) u.val = 0 := by
  simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
    (by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel) : ∀ c, tag c = none → code c ≠ 0 → ∑ u : Fin 4, maskSign (e c) u.val = 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def offsetsWord : ℕ := 0x47a311288c421b0b8441e09027fbf5eef175ba1cadf6f36daacf6632d84bc59ab552a6522851e863e9acd46732188a0471f0b0562a138843618078180600
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def offsets (i : ℕ) : ℕ := (offsetsWord >>> (9 * i)) &&& 0x1ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cellsWord : ℕ := 0x6c198acea9a7ca927c95815fb7c5575354397afa825f77d6f49315b52547c18ab274973f054ac6aba77001215952d452b49b2655553d41294a3246c9b0da7684851ff3d4ccf9cdd2d3cecfaf5ad66c8b1e502bdd612ce899260f76c4501731bf56749ced2e69579c5191b28c73145614c510e4360d0adea5a8e077e5f3c9b1ec495653942388da33aafab69b80dfd7be526a99e3d8a7284933c03cad6a7a872ac6b16acaaaa79ca709b65694a518e6358d21b86616aeab9ad66398a5e8a628892ac2aca71c8711b41b068162eeb8ada9da7298a027f9ee649865f8aa278960c82e0784e54d514fe017fdedc3258c9320c42b4aa2a0731c06e15454140380dc330701905cadaa6a89ce6f9ba1c86217af0b82dc65184600ac27098bb2e4b627c9b268821f87d1906217c2a0a0250380a024108eac257331743c0d6d4e4ff2fe8f96e217844b05e837543f9ea6e99a067e9f20d82a08a789c264811fc7c0340b0209561b0464f8540b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cells (i : ℕ) : ℕ := (cellsWord >>> (10 * i)) &&& 0x3ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ranksWord : ℕ := 0x28000000400000010000000a00000004408020110001001c070400003c060180f0000100040000002000100080000001000100008044110200001c10040070000603c0f018000000028000000a0000002000000080000002a04e2b848280870b48d09c801980c1b00618000000400000028000000a000000100000000e02008038000340701c0d0000c018060300000000200000004000c0010000000800000000000000000000000000000000000000000000000006000000080000002000000180000004b114a512c400a8242102a0800900c6302400000000800000040000001000000020000000140b02c05000040280a0100000c0902403000010006000800180000004000400100000000502008014000100701c04000030180600c0000000080000006000000180000002000000120a5114a8100272102421c200186300c6600000000400000008000000200000010000000000000000000000000000000000000000000000000080010000000000000010002000000014020080500004004010100000c00000030000000000000000000000000000000000000042114451084008424090210800000c0300000000000800000020000000000000000000000080200802000010040100400000000000000000000000000008000000200000000000000020080200800004010040100000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ranks (i : ℕ) : ℕ := (ranksWord >>> (5 * i)) &&& 0x1f
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rank (c : Cell 29) : ℕ := ranks (cellId c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def size (j : Fin 55) : ℕ := counts[j.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def site (j : Fin 55) (v : ℕ) : Cell 29 :=
  let c := cells (offsets j.val + v)
  (Fin.ofNat 29 (c / 29), Fin.ofNat 29 c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sizes : ∀ j, m j = (fiber tag j).card := by
  have toSite : ∀ c, (tag c).all (fun j => decide
      (rank c < size j ∧ site j (rank c) = c)) = true := by (rintro ⟨r,c⟩; revert c; fin_cases r <;> decide +kernel)
  have toRank : ∀ j (i : Fin (size j)), tag (site j i.val) = some j ∧
      rank (site j i.val) = i.val := by (intro i; fin_cases i <;> decide +kernel)
  intro j
  let f : Fin (size j) → Cell 29 := fun i => site j i.val
  have hinj : Function.Injective f := by
    intro u v he
    exact Fin.ext ((toRank j u).2.symm.trans ((congrArg rank he).trans (toRank j v).2))
  have himage : Finset.univ.image f = fiber tag j := by
    ext c
    simp only [fiber, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i,rfl⟩
      exact (toRank j i).1
    · intro he
      have hh : rank c < size j ∧ site j (rank c) = c := by simpa [he] using toSite c
      exact ⟨⟨rank c,hh.1⟩,hh.2⟩
  rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scalar_products :
    (∀ j, ∑ s : Fin 256, signs s j = 0) ∧
    (∀ i j, ∑ s : Fin 256, signs s i * signs s j = ((if i=j then 256 else 0 : ℕ):ℤ)) := by
  apply sign_tables neg H256.mask H256.mean H256.means
    (fun j => Fin.ofNat 256 columns[j.val]!)
    (fun i j => Fin.ofNat 256 (columns[i.val]! ^^^ columns[j.val]!)) <;> (intro i; fin_cases i <;> decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRowWord : ℕ := 0x20202020e020212020e020202020
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fixedInRow (i : ℕ) : ℕ := (fixedInRowWord >>> (4 * i)) &&& 0xf

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_card : fixed.card = 53 := by
  rw [fixed, Finset.card_filter, Fintype.sum_prod_type]
  have hr (r : Fin 29) : (∑ c : Fin 29, if code (r,c) = 0 then 1 else 0) = fixedInRow r.val := by
    fin_cases r <;> decide +kernel
  simp_rw [hr]
  decide +kernel

end LightsOutBridge.Walsh.Grid29

end

section

namespace LightsOutBounds

/- One place per column. Multiplication by a natural row weight and addition
perform all column counts simultaneously. -/
def encodeCols (base : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + base * encodeCols base k (fun j => f (j+1))

private theorem encode_add (base k : ℕ) (f g : ℕ → ℕ) :
    encodeCols base k (fun j => f j + g j) = encodeCols base k f + encodeCols base k g := by
  induction k generalizing f g with
  | zero => simp [encodeCols]
  | succ k ih =>
    simp only [encodeCols, ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

private theorem encode_mul (base k c : ℕ) (f : ℕ → ℕ) :
    encodeCols base k (fun j => c * f j) = c * encodeCols base k f := by
  induction k generalizing f with
  | zero => simp [encodeCols]
  | succ k ih => simp only [encodeCols, ih (fun j => f (j+1))]; ring

private theorem encode_zero (base k : ℕ) : encodeCols base k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [encodeCols, ih]

private theorem digit_encode (base k j : ℕ) (f : ℕ → ℕ) (hb : 0 < base)
    (hj : j < k) (hf : ∀ i, i < k → f i < base) :
    encodeCols base k f / base ^ j % base = f j := by
  induction k generalizing f j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [encodeCols, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, encodeCols, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      exact ih j (fun i => f (i+1)) (by omega) (fun i hi => hf (i+1) (by omega))

def weightTotal {r : ℕ} : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 + weightTotal l

private theorem mass_cast {r : ℕ} (w : Weights r) : (weightTotal w : ℤ) = mass w := by
  induction w with
  | nil => rfl
  | cons p l ih => simp [weightTotal, mass, ih]

def packedCount {r : ℕ} (rows : Fin r → ℕ) : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 * rows p.1 + packedCount rows l

def countNeg {r : ℕ} (neg : Fin r → ℕ → Bool) (j : ℕ) : Weights r → ℕ
  | [] => 0
  | p :: l => p.2 * (neg p.1 j).toNat + countNeg neg j l

private theorem count_le {r : ℕ} (neg : Fin r → ℕ → Bool) (j : ℕ) (w : Weights r) :
    countNeg neg j w ≤ weightTotal w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases he : neg p.1 j <;> simp [countNeg, weightTotal, he] <;> omega

private theorem pack_eq {r : ℕ} (base k : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols base k (fun j => (neg s j).toNat)) (w : Weights r) :
    packedCount rows w = encodeCols base k (fun j => countNeg neg j w) := by
  induction w with
  | nil => exact (encode_zero base k).symm
  | cons p w ih =>
    change p.2 * rows p.1 + packedCount rows w =
      encodeCols base k (fun j => p.2 * (neg p.1 j).toNat + countNeg neg j w)
    rw [encode_add, encode_mul, ← hrows, ih]

def signOf {r k : ℕ} (neg : Fin r → ℕ → Bool) : Signs r k :=
  fun s j => if neg s j.val then -1 else 1

private theorem sign_count {r k : ℕ} (neg : Fin r → ℕ → Bool) (j : Fin k) (w : Weights r) :
    combination (signOf neg) j w = (weightTotal w : ℤ) - 2 * countNeg neg j.val w := by
  induction w with
  | nil => simp [weightTotal, combination, countNeg]
  | cons p w ih =>
    cases he : neg p.1 j.val <;>
      simp [signOf, combination, countNeg, weightTotal, ih, he] <;> ring

/- Below the packing base all weighted column counts can be extracted without a carry. -/
theorem packed_combination {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (w : Weights r) (h : weightTotal w < 2^bits) (j : Fin k) :
    combination (signOf neg) j w = (weightTotal w : ℤ) -
      2 * ((packedCount rows w >>> (bits*j.val) % (2^bits) : ℕ) : ℤ) := by
  rw [sign_count, pack_eq (2^bits) k neg rows hrows, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [digit_encode (2^bits) k j.val _ (by positivity) j.isLt
    (fun i _ => lt_of_le_of_lt (count_le _ _ _) h)]


def fastCuts {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ)
    (b : Box k) (w : Weights r) : Bool :=
  let total := weightTotal w
  let packed := packedCount rows w
  decide (total < 2^bits) &&
    decide ((∑ j : Fin k,
      (fun c : ℤ => max (c * (b j).1) (c * (b j).2))
        ((total : ℤ) - 2 * (((packed >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ))) < -h * total)

theorem fastCuts_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (b : Box k) (w : Weights r) (hc : fastCuts bits rows h b w = true) :
    cuts (signOf neg) h b w = true := by
  simp only [fastCuts, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [cuts, decide_eq_true_eq, packed_combination bits neg rows hrows w hc.1,
    ← mass_cast]
  exact hc.2

def fastCheck {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ) (parity : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → Box k → Bool
  | .empty i, b => decide ((b i).2 < (b i).1)
  | .leaf id, b => fastCuts bits rows h b (ws id)
  | .split i c l t, b => decide (c % 2 = parity i % 2) &&
      fastCheck bits rows h parity ws l (below b i c) &&
      fastCheck bits rows h parity ws t (above b i c)

theorem fastCheck_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (ws : ℕ → Weights r) (t : Tree k) (b : Box k)
    (hc : fastCheck bits rows h p ws t b = true) : check (signOf neg) h p ws t b = true := by
  induction t generalizing b with
  | empty i => exact hc
  | leaf id => exact fastCuts_sound bits neg rows hrows h b (ws id) hc
  | split i c l t hl ht =>
    simp only [fastCheck, Bool.and_eq_true] at hc
    simp only [check, Bool.and_eq_true]
    exact ⟨⟨hc.1.1, hl _ hc.1.2⟩, ht _ hc.2⟩

end LightsOutBounds

end

section

namespace LightsOutBounds

/- Row indices are delta-encoded in ascending order; all weights are positive. -/
private def unpackWeights256 (rb wb : ℕ) : ℕ → ℕ → ℕ → Weights 256
  | 0, _, _ => []
  | n+1, next, bits =>
    let idx := next + bits % (2^rb)
    let weight := ((bits >>> rb) % (2^wb)) + 1
    (⟨idx % 256, Nat.mod_lt _ (by decide)⟩, weight) ::
      unpackWeights256 rb wb n (idx+1) (bits >>> (rb+wb))

def readWeights (raw : ℕ) : Weights 256 :=
  unpackWeights256 ((raw >>> 8) % 16) ((raw >>> 12) % 32) (raw % 256) 0 (raw >>> 17)

/- The certificate tree is in prefix order. The finite fuel bounds the depth. -/
def readTree (k : ℕ) [NeZero k] : ℕ → ℕ → Tree k × ℕ
  | 0, bits => (.leaf (bits % 128 / 2), bits >>> 7)
  | d+1, bits =>
    if bits % 2 = 0 then (.leaf (bits % 128 / 2), bits >>> 7)
    else
      let col : Fin k := ⟨((bits >>> 1) % 64) % k, Nat.mod_lt _ (NeZero.pos k)⟩
      let cut : ℤ := (((bits >>> 7) % 16 : ℕ) : ℤ) - 6
      let (l, more) := readTree k d (bits >>> 11)
      let (r, rest) := readTree k d more
      (.split col cut l r, rest)

def traceBox {k : ℕ} [NeZero k] : ℕ → ℕ → Box k → Box k
  | 0, _, b => b
  | d+1, bits, b =>
    let i : Fin k := ⟨((bits >>> 1) % 64) % k, Nat.mod_lt _ (NeZero.pos k)⟩
    let c : ℤ := (((bits >>> 7) % 16 : ℕ) : ℤ) - 6
    traceBox d (bits >>> 11) (if bits % 2 = 0 then below b i c else above b i c)

def Infeasible {r k : ℕ} (a : Signs r k) (h : ℤ) (p : Fin k → ℤ) (b : Box k) : Prop :=
  ∀ x : Fin k → ℤ, (∀ j, (b j).1 ≤ x j ∧ x j ≤ (b j).2) →
    (∀ j, x j % 2 = p j % 2) → ¬∀ s, -h ≤ ∑ j, a s j*x j

theorem split_infeasible {r k : ℕ} {a : Signs r k} {h : ℤ} {p : Fin k → ℤ}
    {b : Box k} (i : Fin k) (c : ℤ) (he : c % 2 = p i % 2)
    (l : Infeasible a h p (below b i c)) (t : Infeasible a h p (above b i c)) :
    Infeasible a h p b := by
  intro x bx px hr
  by_cases hx : x i ≤ c
  · refine l x (fun j => ?_) px hr
    by_cases hj : j = i
    · subst j
      simpa [below] using And.intro (bx i).1 hx
    · simpa [below, Function.update_of_ne hj] using bx j
  · have hxi : c+2 ≤ x i := by have := px i; omega
    refine t x (fun j => ?_) px hr
    by_cases hj : j = i
    · subst j
      simpa [above] using And.intro hxi (bx i).2
    · simpa [above, Function.update_of_ne hj] using bx j

end LightsOutBounds


namespace LightsOutBounds
theorem transportCertifiedBox {r k : ℕ} {a : Signs r k} {h : ℤ} {p : Fin k → ℤ}
    {src dest : Box k} (hf : Infeasible a h p src) (equal : ∀ j, src j = dest j) :
    Infeasible a h p dest := by
  simpa only [← funext equal] using hf
end LightsOutBounds

end

section

namespace LightsOutBounds.N4

theorem infeasible : Infeasible signs 0 parity bounds := by
  intro x hx _ _
  have h := hx 0
  change 1 ≤ x 0 ∧ x 0 ≤ -1 at h
  omega

end LightsOutBounds.N4

end

section

namespace LightsOutBounds

def spread32 (n : ℕ) : ℕ :=
  let n := (n ||| (n <<< 992)) &&& 0xffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  let n := (n ||| (n <<< 496)) &&& 0xffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff
  let n := (n ||| (n <<< 248)) &&& 0xff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff
  let n := (n ||| (n <<< 124)) &&& 0xf0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f
  let n := (n ||| (n <<< 62)) &&& 0x30000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003
  let n := (n ||| (n <<< 31)) &&& 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
  n
namespace N9
def rawRows : Array ℕ := #[0x0,0x6aa48f01550741,0xfe92a50ff758a,0x654da551aa72cb,0x133ffc647d560c,0x799b736528514d,0x1cd6d634822386,0x76725935d724c7,0x6c0e2f79605010,0x6aaa078355751,0x63e705299f259a,0x9438a28ca22db,0x7f31d31d1d061c,0x15955c1c48015d,0x70d8f94de27396,0x1a7c764cb774d7,0x4fcfcf818667e0,0x256b4080d360a1,0x4026e5d179126a,0x2a826ad02c152b,0x5cf033e5fb31ec,0x3654bce4ae36ad,0x531919b5044466,0x39bd96b4514327,0x23c1e0f8e637f0,0x49656ff9b330b1,0x2c28caa819427a,0x468c45a94c453b,0x30fe1c9c9b61fc,0x5a5a939dce66bd,0x3f1736cc641476,0x55b3b9cd311337,0x700ff001f87800,0x1aab7f00ad7f41,0x7fe6da51070d8a,0x15425550520acb,0x63300c65852e0c,0x9948364d0294d,0x6cd926357a5b86,0x67da9342f5cc7,0x1c01df78982810,0x76a55079cd2f51,0x13e8f528675d9a,0x794c7a29325adb,0xf3e231ce57e1c,0x659aac1db0795d,0xd7094c1a0b96,0x6a73864d4f0cd7,0x3fc03f807e1fe0,0x5564b0812b18a1,0x302915d0816a6a,0x5a8d9ad1d46d2b,0x2cffc3e40349ec,0x465b4ce5564ead,0x2316e9b4fc3c66,0x49b266b5a93b27,0x53ce10f91e4ff0,0x396a9ff84b48b1,0x5c273aa9e13a7a,0x3683b5a8b43d3b,0x40f1ec9d6319fc,0x2a55639c361ebd,0x4f18c6cd9c6c76,0x25bc49ccc96b37,0x7ff00001ff8000,0x15548f00aa8741,0x70192a5100f58a,0x1abda55055f2cb,0x6ccffc6582d60c,0x66b7364d7d14d,0x6326d6357da386,0x982593428a4c7,0x13fe2f789fd010,0x795aa079cad751,0x1c17052860a59a,0x76b38a2935a2db,0xc1d31ce2861c,0x6a655c1db7815d,0xf28f94c1df396,0x658c764d48f4d7,0x303fcf8079e7e0,0x5a9b40812ce0a1,0x3fd6e5d086926a,0x55726ad1d3952b,0x230033e404b1ec,0x49a4bce551b6ad,0x2ce919b4fbc466,0x464d96b5aec327,0x5c31e0f919b7f0,0x36956ff84cb0b1,0x53d8caa9e6c27a,0x397c45a8b3c53b,0x4f0e1c9d64e1fc,0x25aa939c31e6bd,0x40e736cd9b9476,0x2a43b9ccce9337,0xffff00007f800,0x655b7f0152ff41,0x16da50f88d8a,0x6ab25551ad8acb,0x1cc00c647aae0c,0x766483652fa94d,0x1329263485db86,0x798da935d0dcc7,0x63f1df7967a810,0x955507832af51,0x6c18f52998dd9a,0x6bc7a28cddadb,0x70ce231d1afe1c,0x1a6aac1c4ff95d,0x7f27094de58b96,0x1583864cb08cd7,0x40303f81819fe0,0x2a94b080d498a1,0x4fd915d17eea6a,0x257d9ad02bed2b,0x530fc3e5fcc9ec,0x39ab4ce4a9cead,0x5ce6e9b503bc66,0x364266b456bb27,0x2c3e10f8e1cff0,0x469a9ff9b4c8b1,0x23d73aa81eba7a,0x4973b5a94bbd3b,0x3f01ec9c9c99fc,0x55a5639dc99ebd,0x30e8c6cc63ec76,0x5a4c49cd36eb37,0x7ffffffe000000,0x155b70ff550741,0x7016d5aeff758a,0x1ab25aafaa72cb,0x6cc0039a7d560c,0x6648c9b28514d,0x632929ca822386,0x98da6cbd724c7,0x13f1d087605010,0x79555f86355751,0x1c18fad79f259a,0x76bc75d6ca22db,0xce2ce31d061c,0x6a6aa3e248015d,0xf2706b3e27396,0x658389b2b774d7,0x3030307f8667e0,0x5a94bf7ed360a1,0x3fd91a2f79126a,0x557d952e2c152b,0x230fcc1bfb31ec,0x49ab431aae36ad,0x2ce6e64b044466,0x4642694a514327,0x5c3e1f06e637f0,0x369a9007b330b1,0x53d7355619427a,0x3973ba574c453b,0x4f01e3629b61fc,0x25a56c63ce66bd,0x40e8c932641476,0x2a4c4633311337,0xff00ffff87800,0x655480fead7f41,0x1925af070d8a,0x6abdaaae520acb,0x1ccff39b852e0c,0x766b7c9ad0294d,0x1326d9cb7a5b86,0x798256ca2f5cc7,0x63fe2086982810,0x95aaf87cd2f51,0x6c170ad6675d9a,0x6b385d7325adb,0x70c1dce2e57e1c,0x1a6553e3b0795d,0x7f28f6b21a0b96,0x158c79b34f0cd7,0x403fc07e7e1fe0,0x2a9b4f7f2b18a1,0x4fd6ea2e816a6a,0x2572652fd46d2b,0x53003c1a0349ec,0x39a4b31b564ead,0x5ce9164afc3c66,0x364d994ba93b27,0x2c31ef071e4ff0,0x469560064b48b1,0x23d8c557e13a7a,0x497c4a56b43d3b,0x3f0e13636319fc,0x55aa9c62361ebd,0x30e739339c6c76,0x5a43b632c96b37,0xfffffff8000,0x6aab70feaa8741,0xfe6d5af00f58a,0x65425aae55f2cb,0x1330039b82d60c,0x79948c9ad7d14d,0x1cd929cb7da386,0x767da6ca28a4c7,0x6c01d0869fd010,0x6a55f87cad751,0x63e8fad660a59a,0x94c75d735a2db,0x7f3e2ce2e2861c,0x159aa3e3b7815d,0x70d706b21df396,0x1a7389b348f4d7,0x4fc0307e79e7e0,0x2564bf7f2ce0a1,0x40291a2e86926a,0x2a8d952fd3952b,0x5cffcc1a04b1ec,0x365b431b51b6ad,0x5316e64afbc466,0x39b2694baec327,0x23ce1f0719b7f0,0x496a90064cb0b1,0x2c273557e6c27a,0x4683ba56b3c53b,0x30f1e36364e1fc,0x5a556c6231e6bd,0x3f18c9339b9476,0x55bc4632ce9337,0x70000ffe07f800,0x1aa480ff52ff41,0x7fe925aef88d8a,0x154daaafad8acb,0x633ff39a7aae0c,0x99b7c9b2fa94d,0x6cd6d9ca85db86,0x67256cbd0dcc7,0x1c0e208767a810,0x76aaaf8632af51,0x13e70ad798dd9a,0x794385d6cddadb,0xf31dce31afe1c,0x659553e24ff95d,0xd8f6b3e58b96,0x6a7c79b2b08cd7,0x3fcfc07f819fe0,0x556b4f7ed498a1,0x3026ea2f7eea6a,0x5a82652e2bed2b,0x2cf03c1bfcc9ec,0x4654b31aa9cead,0x2319164b03bc66,0x49bd994a56bb27,0x53c1ef06e1cff0,0x39656007b4c8b1,0x5c28c5561eba7a,0x368c4a574bbd3b,0x40fe13629c99fc,0x2a5a9c63c99ebd,0x4f17393263ec76,0x25b3b63336eb37]
def packedRows (s : Fin 256) : ℕ := spread32 rawRows[s.val]!
def neg (s : Fin 256) (j : ℕ) : Bool := negMasks[j]!.testBit s.val
theorem rows_correct : ∀ s, packedRows s = encodeCols (2^32) 55 (fun j => (neg s j).toNat) := by decide +kernel
end N9

namespace N16
def rawRows : Array ℕ := #[0x0,0x2a41c4b807aa4a5,0x808bc4d2c2cc4c6,0xaaca006ac566063,0xc4e66aaca300e08,0xeea7ae14a4aaaad,0x446dae7e61ccace,0x6e2c6ac66666e6b,0xb8088c88cbf08f0,0x92494830cc5ac55,0x3883485a093cc36,0x12c28ce20e96893,0x7ceee62468f06f8,0x56af229c6f5a25d,0xfc6522f6aa3c23e,0xd624e64ead9669b,0xcf0cf0cf0c00f00,0xe54d34770baaba5,0x4f87341dceccbc6,0x65c6f0a5c966f63,0xbea9a63af00108,0x21ab5edba8aa5ad,0x8b615eb16dcc5ce,0xa1209a096a6616b,0x77047c47c7f07f0,0x5d45b8ffc05a355,0xf78fb895053c336,0xddce7c2d0296793,0xb3e216eb64f09f8,0x99a3d253635ad5d,0x3369d239a63cd3e,0x19281681a19699b,0xf00f00f00fff000,0xda4ec44808554a5,0x7084c422cd334c6,0x5ac5009aca99063,0x34e96a5cacffe08,0x1ea8aee4ab55aad,0xb462ae8e6e33ace,0x9e236a366999e6b,0x48078c78c40f8f0,0x624648c0c3a5c55,0xc88c48aa06c3c36,0xe2cd8c120169893,0x8ce1e6d4670f6f8,0xa6a0226c60a525d,0xc6a2206a5c323e,0x262be6bea26969b,0x3f03f03f03fff00,0x154234870455ba5,0xbf8834edc133bc6,0x95c9f055c699f63,0xfbe59a93a0ff108,0xd1a45e2ba7555ad,0x7b6e5e4162335ce,0x512f9af9659916b,0x870b7cb7c80f7f0,0xad4ab80fcfa5355,0x780b8650ac3336,0x2dc17cdd0d69793,0x43ed161b6b0f9f8,0x69acd2a36ca5d5d,0xc366d2c9a9c3d3e,0xe9271671ae6999b,0xfff000fff000000,0xd5b1c447f7aa4a5,0x7f7bc42d32cc4c6,0x553a00953566063,0x3b166a535300e08,0x1157aeeb54aaaad,0xbb9dae8191ccace,0x91dc6a399666e6b,0x47f88c773bf08f0,0x6db948cf3c5ac55,0xc77348a5f93cc36,0xed328c1dfe96893,0x831ee6db98f06f8,0xa95f22639f5a25d,0x39522095a3c23e,0x29d4e6b15d9669b,0x30fcf030fc00f00,0x1abd3488fbaaba5,0xb07734e23eccbc6,0x9a36f05a3966f63,0xf41a9a9c5f00108,0xde5b5e2458aa5ad,0x74915e4e9dcc5ce,0x5ed09af69a6616b,0x88f47cb837f07f0,0xa2b5b800305a355,0x87fb86af53c336,0x223e7cd2f296793,0x4c12161494f09f8,0x6653d2ac935ad5d,0xcc99d2c6563cd3e,0xe6d8167e519699b,0xfff000fffff000,0x25bec4b7f8554a5,0x8f74c4dd3d334c6,0xa53500653a99063,0xcb196aa35cffe08,0xe158ae1b5b55aad,0x4b92ae719e33ace,0x61d36ac99999e6b,0xb7f78c87340f8f0,0x9db6483f33a5c55,0x377c4855f6c3c36,0x1d3d8cedf169893,0x7311e62b970f6f8,0x5950229390a525d,0xf39a22f955c323e,0xd9dbe641526969b,0xc0f3f0c0f3fff00,0xeab23478f455ba5,0x407834123133bc6,0x6a39f0aa3699f63,0x4159a6c50ff108,0x2e545ed457555ad,0x849e5ebe92335ce,0xaedf9a06959916b,0x78fb7c48380f7f0,0x52bab8f03fa5355,0xf870b89afac3336,0xd2317c22fd69793,0xbc1d16e49b0f9f8,0x965cd25c9ca5d5d,0x3c96d23659c3d3e,0x16d7168e5e6999b,0xffffff000000000,0xd5be3bb807aa4a5,0x7f743bd2c2cc4c6,0x5535ff6ac566063,0x3b1995aca300e08,0x11585114a4aaaad,0xbb92517e61ccace,0x91d395c66666e6b,0x47f77388cbf08f0,0x6db6b730cc5ac55,0xc77cb75a093cc36,0xed3d73e20e96893,0x8311192468f06f8,0xa950dd9c6f5a25d,0x39addf6aa3c23e,0x29db194ead9669b,0x30f30fcf0c00f00,0x1ab2cb770baaba5,0xb078cb1dceccbc6,0x9a390fa5c966f63,0xf4156563af00108,0xde54a1dba8aa5ad,0x749ea1b16dcc5ce,0x5edf65096a6616b,0x88fb8347c7f07f0,0xa2ba47ffc05a355,0x8704795053c336,0x2231832d0296793,0x4c1de9eb64f09f8,0x665c2d53635ad5d,0xcc962d39a63cd3e,0xe6d7e981a19699b,0xff0fff00fff000,0x25b13b4808554a5,0x8f7b3b22cd334c6,0xa53aff9aca99063,0xcb16955cacffe08,0xe15751e4ab55aad,0x4b9d518e6e33ace,0x61dc95366999e6b,0xb7f87378c40f8f0,0x9db9b7c0c3a5c55,0x3773b7aa06c3c36,0x1d3273120169893,0x731e19d4670f6f8,0x595fdd6c60a525d,0xf395dd06a5c323e,0xd9d419bea26969b,0xc0fc0f3f03fff00,0xeabdcb870455ba5,0x4077cbedc133bc6,0x6a360f55c699f63,0x41a6593a0ff108,0x2e5ba12ba7555ad,0x8491a14162335ce,0xaed065f9659916b,0x78f483b7c80f7f0,0x52b5470fcfa5355,0xf87f47650ac3336,0xd23e83dd0d69793,0xbc12e91b6b0f9f8,0x96532da36ca5d5d,0x3c992dc9a9c3d3e,0x16d8e971ae6999b,0xffffff000000,0x2a4e3b47f7aa4a5,0x80843b2d32cc4c6,0xaac5ff953566063,0xc4e995535300e08,0xeea851eb54aaaad,0x4462518191ccace,0x6e2395399666e6b,0xb80773773bf08f0,0x9246b7cf3c5ac55,0x388cb7a5f93cc36,0x12cd731dfe96893,0x7ce119db98f06f8,0x56a0dd639f5a25d,0xfc6add095a3c23e,0xd62b19b15d9669b,0xcf030f30fc00f00,0xe542cb88fbaaba5,0x4f88cbe23eccbc6,0x65c90f5a3966f63,0xbe5659c5f00108,0x21a4a12458aa5ad,0x8b6ea14e9dcc5ce,0xa12f65f69a6616b,0x770b83b837f07f0,0x5d4a4700305a355,0xf780476af53c336,0xddc183d2f296793,0xb3ede91494f09f8,0x99ac2dac935ad5d,0x33662dc6563cd3e,0x1927e97e519699b,0xf000ff0fffff000,0xda413bb7f8554a5,0x708b3bdd3d334c6,0x5acaff653a99063,0x34e695a35cffe08,0x1ea7511b5b55aad,0xb46d51719e33ace,0x9e2c95c99999e6b,0x48087387340f8f0,0x6249b73f33a5c55,0xc883b755f6c3c36,0xe2c273edf169893,0x8cee192b970f6f8,0xa6afdd9390a525d,0xc65ddf955c323e,0x26241941526969b,0x3f0c0fc0f3fff00,0x154dcb78f455ba5,0xbf87cb123133bc6,0x95c60faa3699f63,0xfbea656c50ff108,0xd1aba1d457555ad,0x7b61a1be92335ce,0x51206506959916b,0x87048348380f7f0,0xad4547f03fa5355,0x78f479afac3336,0x2dce8322fd69793,0x43e2e9e49b0f9f8,0x69a32d5c9ca5d5d,0xc3692d3659c3d3e,0xe928e98e5e6999b]
def packedRows (s : Fin 256) : ℕ := spread32 rawRows[s.val]!
def neg (s : Fin 256) (j : ℕ) : Bool := negMasks[j]!.testBit s.val
theorem rows_correct : ∀ s, packedRows s = encodeCols (2^32) 60 (fun j => (neg s j).toNat) := by decide +kernel
end N16

namespace N29
def rawRows : Array ℕ := #[0x0,0x5665a578c0fda1,0x5f5ece2d3c80c2,0x93b6b55fc7d63,0x64e5004da8e904,0x3280a5356814a5,0x3bbbce609469c6,0x6dde6b18549467,0x6f760831313008,0x3913ad49f1cda9,0x3028c61c0db0ca,0x664d6364cd4d6b,0xb93087c99d90c,0x5df6ad045924ad,0x54cdc651a559ce,0x2a8632965a46f,0x7447f041c1c1f0,0x22225539013c51,0x2b193e6cfd4132,0x7d7c9b143dbc93,0x10a2f00c6928f4,0x46c75574a9d555,0x4ffc3e2155a836,0x19999b59955597,0x1b31f870f0f1f8,0x4d545d08300c59,0x446f365dcc713a,0x120a93250c8c9b,0x7fd4f83d5818fc,0x29b15d4598e55d,0x208a361064983e,0x76ef9368a4659f,0x7878007e01fe00,0x2e1da506c103a1,0x2726ce533d7ec2,0x71436b2bfd8363,0x1c9d0033a91704,0x4af8a54b69eaa5,0x43c3ce1e9597c6,0x15a66b66556a67,0x170e084f30ce08,0x416bad37f033a9,0x4850c6620c4eca,0x1e35631accb36b,0x73eb080298270c,0x258ead7a58daad,0x2cb5c62fa4a7ce,0x7ad06357645a6f,0xc3ff03fc03ff0,0x5a5a554700c251,0x53613e12fcbf32,0x5049b6a3c4293,0x68daf07268d6f4,0x3ebf550aa82b55,0x37843e5f545636,0x61e19b2794ab97,0x6349f80ef10ff8,0x352c5d7631f259,0x3c173623cd8f3a,0x6a72935b0d729b,0x7acf84359e6fc,0x51c95d3b991b5d,0x58f2366e65663e,0xe979316a59b9f,0x7f80007ffe0000,0x29e5a5073efda1,0x20dece52c280c2,0x76bb6b2a027d63,0x1b65003256e904,0x4d00a54a9614a5,0x443bce1f6a69c6,0x125e6b67aa9467,0x10f6084ecf3008,0x4693ad360fcda9,0x4fa8c663f3b0ca,0x19cd631b334d6b,0x7413080367d90c,0x2276ad7ba724ad,0x2b4dc62e5b59ce,0x7d2863569ba46f,0xbc7f03e3fc1f0,0x5da25546ff3c51,0x54993e13034132,0x2fc9b6bc3bc93,0x6f22f0739728f4,0x3947550b57d555,0x307c3e5eaba836,0x66199b266b5597,0x64b1f80f0ef1f8,0x32d45d77ce0c59,0x3bef362232713a,0x6d8a935af28c9b,0x54f842a618fc,0x56315d3a66e55d,0x5f0a366f9a983e,0x96f93175a659f,0x7f80001fffe00,0x519da5793f03a1,0x58a6ce2cc37ec2,0xec36b54038363,0x631d004c571704,0x3578a53497eaa5,0x3c43ce616b97c6,0x6a266b19ab6a67,0x688e0830cece08,0x3eebad480e33a9,0x37d0c61df24eca,0x61b5636532b36b,0xc6b087d66270c,0x5a0ead05a6daad,0x5335c6505aa7ce,0x55063289a5a6f,0x73bff0403e3ff0,0x25da5538fec251,0x2ce13e6d02bf32,0x7a849b15c24293,0x175af00d96d6f4,0x413f5575562b55,0x48043e20aa5636,0x1e619b586aab97,0x1cc9f8710f0ff8,0x4aac5d09cff259,0x4397365c338f3a,0x15f29324f3729b,0x782cf83ca7e6fc,0x2e495d44671b5d,0x277236119b663e,0x711793695b9b9f,0x7fffff80000000,0x299a5af8c0fda1,0x20a131ad3c80c2,0x76c494d5fc7d63,0x1b1affcda8e904,0x4d7f5ab56814a5,0x444431e09469c6,0x12219498549467,0x1089f7b1313008,0x46ec52c9f1cda9,0x4fd7399c0db0ca,0x19b29ce4cd4d6b,0x746cf7fc99d90c,0x220952845924ad,0x2b3239d1a559ce,0x7d579ca965a46f,0xbb80fc1c1c1f0,0x5dddaab9013c51,0x54e6c1ecfd4132,0x28364943dbc93,0x6f5d0f8c6928f4,0x3938aaf4a9d555,0x3003c1a155a836,0x666664d9955597,0x64ce07f0f0f1f8,0x32aba288300c59,0x3b90c9ddcc713a,0x6df56ca50c8c9b,0x2b07bd5818fc,0x564ea2c598e55d,0x5f75c99064983e,0x9106ce8a4659f,0x787fffe01fe00,0x51e25a86c103a1,0x58d931d33d7ec2,0xebc94abfd8363,0x6362ffb3a91704,0x35075acb69eaa5,0x3c3c319e9597c6,0x6a5994e6556a67,0x68f1f7cf30ce08,0x3e9452b7f033a9,0x37af39e20c4eca,0x61ca9c9accb36b,0xc14f78298270c,0x5a7152fa58daad,0x534a39afa4a7ce,0x52f9cd7645a6f,0x73c00fbfc03ff0,0x25a5aac700c251,0x2c9ec192fcbf32,0x7afb64ea3c4293,0x17250ff268d6f4,0x4140aa8aa82b55,0x487bc1df545636,0x1e1e64a794ab97,0x1cb6078ef10ff8,0x4ad3a2f631f259,0x43e8c9a3cd8f3a,0x158d6cdb0d729b,0x785307c359e6fc,0x2e36a2bb991b5d,0x270dc9ee65663e,0x71686c96a59b9f,0x7ffffffe0000,0x561a5a873efda1,0x5f2131d2c280c2,0x94494aa027d63,0x649affb256e904,0x32ff5aca9614a5,0x3bc4319f6a69c6,0x6da194e7aa9467,0x6f09f7cecf3008,0x396c52b60fcda9,0x305739e3f3b0ca,0x66329c9b334d6b,0xbecf78367d90c,0x5d8952fba724ad,0x54b239ae5b59ce,0x2d79cd69ba46f,0x74380fbe3fc1f0,0x225daac6ff3c51,0x2b66c193034132,0x7d0364ebc3bc93,0x10dd0ff39728f4,0x46b8aa8b57d555,0x4f83c1deaba836,0x19e664a66b5597,0x1b4e078f0ef1f8,0x4d2ba2f7ce0c59,0x4410c9a232713a,0x12756cdaf28c9b,0x7fab07c2a618fc,0x29cea2ba66e55d,0x20f5c9ef9a983e,0x76906c975a659f,0x7807ff81fffe00,0x2e625af93f03a1,0x275931acc37ec2,0x713c94d4038363,0x1ce2ffcc571704,0x4a875ab497eaa5,0x43bc31e16b97c6,0x15d99499ab6a67,0x1771f7b0cece08,0x411452c80e33a9,0x482f399df24eca,0x1e4a9ce532b36b,0x7394f7fd66270c,0x25f15285a6daad,0x2cca39d05aa7ce,0x7aaf9ca89a5a6f,0xc400fc03e3ff0,0x5a25aab8fec251,0x531ec1ed02bf32,0x57b6495c24293,0x68a50f8d96d6f4,0x3ec0aaf5562b55,0x37fbc1a0aa5636,0x619e64d86aab97,0x633607f10f0ff8,0x3553a289cff259,0x3c68c9dc338f3a,0x6a0d6ca4f3729b,0x7d307bca7e6fc,0x51b6a2c4671b5d,0x588dc9919b663e,0xee86ce95b9b9f]
def packedRows (s : Fin 256) : ℕ := spread32 rawRows[s.val]!
def neg (s : Fin 256) (j : ℕ) : Bool := negMasks[j]!.testBit s.val
theorem rows_correct : ∀ s, packedRows s = encodeCols (2^32) 55 (fun j => (neg s j).toNat) := by decide +kernel
end N29

end LightsOutBounds

end

section

namespace LightsOutBounds

def rawCost (bits : ℕ) (total : ℤ) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | n+1, packed, low, high =>
    let c : ℤ := total - 2 * ((packed % (2^bits) : ℕ) : ℤ)
    let lo : ℤ := ((low % 16 : ℕ) : ℤ) - 6
    let hi : ℤ := ((high % 16 : ℕ) : ℤ) - 6
    max (c*lo) (c*hi) + rawCost bits total n (packed >>> bits) (low >>> 4) (high >>> 4)

def unpackBox (k low high : ℕ) : Box k := fun j =>
  ((((low >>> (4*j.val)) % 16 : ℕ) : ℤ) - 6, (((high >>> (4*j.val)) % 16 : ℕ) : ℤ) - 6)

theorem rawCost_eq (bits k packed low high : ℕ) (total : ℤ) :
    rawCost bits total k packed low high = ∑ j : Fin k,
      (fun c : ℤ => max (c * (unpackBox k low high j).1) (c * (unpackBox k low high j).2))
        (total - 2 * (((packed >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ)) := by
  induction k generalizing packed low high with
  | zero => simp [rawCost]
  | succ k ih =>
    rw [rawCost, Fin.sum_univ_succ, ih]
    simp only [unpackBox, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero,
      Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.shiftRight_add, add_comm (bits * _) bits,
      add_comm (4 * _) 4]

def radixCut {r : ℕ} (bits k : ℕ) (rows : Fin r → ℕ) (h : ℤ)
    (lo hi : ℕ) (w : Weights r) : Bool :=
  let total := weightTotal w
  decide (total < 2^bits) && decide (rawCost bits total k (packedCount rows w) lo hi < -h * total)

theorem radixCut_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (lo hi : ℕ) (w : Weights r) (hc : radixCut bits k rows h lo hi w = true) :
    cuts (signOf neg) h (unpackBox k lo hi) w = true := by
  apply fastCuts_sound bits neg rows hrows
  simpa only [radixCut, rawCost_eq, fastCuts] using hc

end LightsOutBounds

end

section

namespace LightsOutBounds

private def nib (v j : ℕ) : ℕ := (v >>> (4*j)) % 16

private theorem nib_succ (v j : ℕ) : nib v (j+1) = nib (v/16) j := by
  simp only [nib, Nat.mul_add, Nat.mul_one, add_comm (4*j) 4,
    Nat.shiftRight_eq_div_pow, pow_add, Nat.div_div_eq_div_mul]
  rfl

def putNib (v : ℕ) : ℕ → ℕ → ℕ
  | 0, digit => digit%16 + 16 * (v/16)
  | j+1, digit => v%16 + 16 * putNib (v/16) j digit

private theorem nib_put (v i j digit : ℕ) :
    nib (putNib v i digit) j = if j = i then digit % 16 else nib v j := by
  induction i generalizing v j with
  | zero =>
    cases j with
    | zero => simp [nib, putNib]
    | succ j =>
      rw [nib_succ, putNib, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add, ← nib_succ]
      simp
  | succ i ih =>
    cases j with
    | zero => simp [nib, putNib]
    | succ j =>
      rw [nib_succ, putNib, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add, ih, ← nib_succ]
      simp

private theorem unpack_below {k : ℕ} (lo hi : ℕ) (i : Fin k) (c : ℤ)
    (hl : -6 ≤ c) (hu : c ≤ 9) :
    unpackBox k lo (putNib hi i.val (c+6).toNat) = below (unpackBox k lo hi) i c := by
  funext j
  change ((nib lo j : ℤ)-6, (nib (putNib hi i.val (c+6).toNat) j : ℤ)-6) = _
  rw [nib_put]
  by_cases he : j = i
  · subst j
    simp only [if_true, below, Function.update_self, unpackBox]
    congr 1
    omega
  · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
    simp [hne, below, Function.update_of_ne he, unpackBox, nib]

private theorem unpack_above {k : ℕ} (lo hi : ℕ) (i : Fin k) (c : ℤ)
    (hl : -6 ≤ c) (hu : c ≤ 7) :
    unpackBox k (putNib lo i.val (c+8).toNat) hi = above (unpackBox k lo hi) i c := by
  funext j
  change ((nib (putNib lo i.val (c+8).toNat) j : ℤ)-6, (nib hi j : ℤ)-6) = _
  rw [nib_put]
  by_cases he : j = i
  · subst j
    simp only [if_true, above, Function.update_self, unpackBox]
    congr 1
    omega
  · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
    simp [hne, above, Function.update_of_ne he, unpackBox, nib]

def radixCheck {r k : ℕ} (bits : ℕ) (rows : Fin r → ℕ) (h : ℤ) (p : Fin k → ℤ)
    (ws : ℕ → Weights r) : Tree k → ℕ → ℕ → Bool
  | .empty i, lo, hi => decide (nib hi i < nib lo i)
  | .leaf id, lo, hi => radixCut bits k rows h lo hi (ws id)
  | .split i c l t, lo, hi =>
    decide (-6 ≤ c ∧ c ≤ 7 ∧ c % 2 = p i % 2) &&
    radixCheck bits rows h p ws l lo (putNib hi i.val (c+6).toNat) &&
    radixCheck bits rows h p ws t (putNib lo i.val (c+8).toNat) hi

theorem radixCheck_sound {r k : ℕ} (bits : ℕ) (neg : Fin r → ℕ → Bool) (rows : Fin r → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^bits) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (ws : ℕ → Weights r) (t : Tree k) (lo hi : ℕ)
    (hc : radixCheck bits rows h p ws t lo hi = true) :
    Infeasible (signOf neg) h p (unpackBox k lo hi) := by
  induction t generalizing lo hi with
  | empty i =>
    intro x bx _ _
    have hb := bx i
    change (nib lo i : ℤ)-6 ≤ x i ∧ x i ≤ (nib hi i : ℤ)-6 at hb
    have := of_decide_eq_true hc
    omega
  | leaf id =>
    intro x bx _ hr
    exact cuts_sound _ _ _ _ (radixCut_sound bits neg rows hrows h lo hi _ hc) x bx hr
  | split i c l t hl ht =>
    simp only [radixCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply split_infeasible i c hc.1.1.2.2
    · rw [← unpack_below lo hi i c hc.1.1.1 (by omega)]
      exact hl _ _ hc.1.2
    · rw [← unpack_above lo hi i c hc.1.1.1 hc.1.1.2.1]
      exact ht _ _ hc.2

end LightsOutBounds

end

section

namespace LightsOutBounds

theorem verifyChunk {k : ℕ} [NeZero k] (neg : Fin 256 → ℕ → Bool) (rows : Fin 256 → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^32) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (b : Box k) (low high tree : ℕ) (data : Array ℕ)
    (he : ∀ j, b j = unpackBox k low high j)
    (hc : radixCheck 32 rows h p (fun i => readWeights data[i]!) (readTree k 32 tree).1 low high = true) :
    Infeasible (signOf neg) h p b := by
  rw [funext he]
  exact radixCheck_sound 32 neg rows hrows h p _ _ low high hc

end LightsOutBounds

end

/-! # The path recurrence over the binary field

The zero boundary is indexed by 0. A free path of length n has the
boundary polynomial F (n+1). These lemmas use no Lights Out conjecture. -/

noncomputable section
namespace LightsOutSize
open Polynomial
abbrev K := ZMod 2
abbrev P := Polynomial K

lemma bit (x : K) : x = 0 ∨ x = 1 := by revert x; decide

lemma monic_of_nonzero {p : P} (hp : p ≠ 0) : p.Monic :=
  (bit p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hp)

lemma eq_of_divides {p q : P} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p ∣ q) (h' : q ∣ p) : q = p :=
  eq_of_monic_of_dvd_of_natDegree_le (monic_of_nonzero hp) (monic_of_nonzero hq)
    h (natDegree_le_of_dvd h' hp)

/-- Translation interchanges the two path operators. -/
def shift : P ≃ₐ[K] P := taylorEquiv 1

@[simp] lemma shift_shift (p : P) : shift (shift p) = p := by
  change taylor (1 : K) (taylor 1 p) = p
  rw [taylor_taylor, CharTwo.add_self_eq_zero, taylor_zero]

@[simp] lemma shift_X : shift X = X + 1 := by
  change taylor (1 : K) X = X + 1
  rw [taylor_X, map_one]

@[simp] lemma shift_X_add : shift (X+1) = X := by
  rw [← shift_X, shift_shift]

lemma shift_dvd {p q : P} (h : p ∣ q) : shift p ∣ shift q := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨shift r, map_mul _ _ _⟩

/-- Fibonacci polynomials with initial conditions 0 and 1. -/
def F : ℕ → P
  | 0 => 0
  | 1 => 1
  | n+2 => X * F (n+1) + F n

@[simp] lemma F_zero : F 0 = 0 := by rw [F]
@[simp] lemma F_one : F 1 = 1 := by rw [F]
lemma F_step (n : ℕ) : F (n+2) = X * F (n+1) + F n := by rw [F]
lemma F_two : F 2 = X := by simp [F_step 0]

lemma F_degree (n : ℕ) : F (n+1) ≠ 0 ∧ (F (n+1)).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [F_two]
  | more n h k =>
    have hd : (F (n+2+1)).natDegree = n+2 := by
      rw [F_step (n+1), natDegree_add_eq_left_of_natDegree_lt,
        natDegree_X_mul k.1, k.2]
      rw [h.2, natDegree_X_mul k.1, k.2]
      omega
    refine ⟨?_, hd⟩
    intro h0
    rw [h0, natDegree_zero] at hd
    omega

lemma F_ne {n : ℕ} (h : 0 < n) : F n ≠ 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact (F_degree m).1

lemma F_add (m n : ℕ) :
    F (m+n+1) = F (m+1) * F (n+1) + F m * F n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [F_step m, F_two, F_one, mul_one, mul_comm X]
  | more n h k =>
    rw [show m+(n+2)+1 = (m+n+1)+2 by omega, F_step (m+n+1),
      show m+n+1+1 = m+(n+1)+1 by omega, k, h, F_step (n+1), F_step n]
    ring

lemma F_odd (m : ℕ) : F (2*m+1) = (F (m+1) + F m)^2 := by
  rw [two_mul, F_add, CharTwo.add_sq, sq, sq]

lemma F_double (m : ℕ) : F (2*m) = X * F m ^ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2*(m+1) = (m+1)+m+1 by omega, F_add, F_step m,
      add_mul, mul_comm (F m), add_assoc, CharTwo.add_self_eq_zero, add_zero,
      mul_assoc, sq]

lemma F_consecutive (m : ℕ) : IsCoprime (F m) (F (m+1)) := by
  induction m with
  | zero => exact ⟨0, 1, by simp⟩
  | succ m ih =>
    rw [F_step m]
    exact ih.symm.mul_add_right_right X

lemma F_add_dvd {p : P} {m : ℕ} (h : p ∣ F m) (n : ℕ) :
    p ∣ F (n + m) ↔ p ∣ F n := by
  cases n with
  | zero => simp [h]
  | succ n =>
    rw [show (n+1)+m=m+n+1 by omega, F_add, dvd_add_left (dvd_mul_of_dvd_left h _)]
    exact ⟨fun a => ((F_consecutive m).of_isCoprime_of_dvd_left h).dvd_of_dvd_mul_left a,
      fun a => dvd_mul_of_dvd_right a _⟩

lemma F_add_mul_dvd {p : P} {m : ℕ} (h : p ∣ F m) (n k : ℕ) :
    p ∣ F (n + m * k) ↔ p ∣ F n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, F_add_dvd h, ih]

lemma F_dvd {a b : ℕ} (h : a ∣ b) : F a ∣ F b := by
  obtain ⟨k,rfl⟩ := h
  simpa using (F_add_mul_dvd (dvd_refl (F a)) 0 k).mpr (by simp)

lemma F_gcd {p : P} {m n : ℕ} (h : p ∣ F m) (h' : p ∣ F n) :
    p ∣ F (m.gcd n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa using h'
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ h
    rw [← F_add_mul_dvd h (n % m) (n / m), Nat.mod_add_div]
    exact h'

lemma prime_index {p : P} {m n : ℕ} (hm : m.Prime) (hp : 0 < p.natDegree)
    (h : p ∣ F m) (h' : p ∣ F n) : m ∣ n := by
  by_contra hc
  have k := F_gcd h h'
  rw [(hm.coprime_iff_not_dvd.mpr hc).gcd_eq_one, F_one] at k
  have := natDegree_le_of_dvd k one_ne_zero
  simp at this
  omega

end LightsOutSize
end

/-! # Doubling law for the two boundary polynomials

The extra factors in the doubled gcd are exactly X and X+1 when
the original index is a multiple of three. -/

noncomputable section
namespace LightsOutSize
open Polynomial

def common (p : P) : P := EuclideanDomain.gcd p (shift p)
def D (m : ℕ) := common (F m)
def degreeAt (m : ℕ) := (D m).natDegree

lemma common_left (p : P) : common p ∣ p := EuclideanDomain.gcd_dvd_left _ _
lemma common_right (p : P) : common p ∣ shift p := EuclideanDomain.gcd_dvd_right _ _
lemma dvd_common {p q : P} (h : q ∣ p) (k : q ∣ shift p) : q ∣ common p :=
  EuclideanDomain.dvd_gcd h k

lemma common_ne {p : P} (h : p ≠ 0) : common p ≠ 0 :=
  ne_zero_of_dvd_ne_zero h (common_left p)

lemma D_ne {m : ℕ} (h : 0 < m) : D m ≠ 0 := common_ne (F_ne h)

lemma common_shift (p : P) : shift (common p) = common p := by
  by_cases h : p = 0
  · subst p
    have ha : common 0 = 0 := by simp [common]
    rw [ha, map_zero]
  have h' := common_ne h
  have div : shift (common p) ∣ common p :=
    dvd_common (by simpa using shift_dvd (common_right p)) (shift_dvd (common_left p))
  exact eq_of_divides h' (fun e => h' (shift.injective (e.trans (map_zero shift).symm)))
    (by simpa using shift_dvd div) div

lemma common_bezout (p : P) : ∃ a b, common p = p * a + shift p * b :=
  ⟨_, _, EuclideanDomain.gcd_eq_gcd_ab p (shift p)⟩

lemma common_square {p : P} (h : p ≠ 0) : common (p^2) = common p ^ 2 := by
  apply eq_of_divides (pow_ne_zero _ (common_ne h)) (common_ne (pow_ne_zero _ h))
  · exact dvd_common (pow_dvd_pow_of_dvd (common_left p) _)
      (by rw [map_pow]; exact pow_dvd_pow_of_dvd (common_right p) _)
  · obtain ⟨a,b,hb⟩ := common_bezout p
    rw [hb, CharTwo.add_sq, mul_pow, mul_pow]
    exact dvd_add (dvd_mul_of_dvd_left (common_left (p^2)) _)
      (dvd_mul_of_dvd_left (by rw [← map_pow]; exact common_right _) _)

lemma odd_degree (m : ℕ) : D (2*m+1) = common (F (m+1)+F m) ^ 2 := by
  unfold D
  rw [F_odd]
  apply common_square
  have h := F_ne (show 0 < 2*m+1 by omega)
  rw [F_odd] at h
  exact fun he => h (by simp [he])

lemma D_mono {a b : ℕ} (h : a ∣ b) : D a ∣ D b :=
  dvd_common ((common_left _).trans (F_dvd h))
    ((common_right _).trans (shift_dvd (F_dvd h)))

lemma degreeAt_mono {a b : ℕ} (hb : 0 < b) (h : a ∣ b) :
    degreeAt a ≤ degreeAt b :=
  natDegree_le_of_dvd (D_mono h) (D_ne hb)

lemma D_double_lo (m : ℕ) : D m ^ 2 ∣ D (2*m) := by
  unfold D
  rw [F_double]
  exact dvd_common (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (common_left _) _) _)
    (by rw [map_mul, map_pow]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (common_right _) _) _)

lemma D_double_hi (m : ℕ) : D (2*m) ∣ X * (X+1) * D m ^ 2 := by
  unfold D
  obtain ⟨a,b,hb⟩ := common_bezout (F m)
  rw [F_double, hb, CharTwo.add_sq, mul_pow, mul_pow, mul_add]
  apply dvd_add
  · apply (common_left _).trans
    exact ⟨(X+1)*a^2, by ring⟩
  · apply (common_right _).trans
    rw [map_mul, shift_X, map_pow]
    exact ⟨X*b^2, by ring⟩

lemma Xplus_prime : Prime (X+1 : P) := by
  simpa [CharTwo.sub_eq_add] using (prime_X_sub_C (1 : K))

lemma natDegree_Xplus : (X+1 : P).natDegree = 1 := by
  simpa only [map_one] using natDegree_X_add_C (1 : K)

lemma Xplus_F3 : (X+1 : P) ∣ F 3 := by
  rw [F_step 1, F_two, F_one]
  exact ⟨X+1, by rw [← sq (X+1 : P), CharTwo.add_sq, one_pow, sq]⟩

lemma Xplus_F {m : ℕ} : (X+1 : P) ∣ F m ↔ 3 ∣ m :=
  ⟨prime_index (by decide : Nat.Prime 3) (by rw [natDegree_Xplus]; exact Nat.zero_lt_one) Xplus_F3,
    fun h => Xplus_F3.trans (F_dvd h)⟩

lemma X_not_odd {m : ℕ} (hm : Odd m) : ¬ (X : P) ∣ F m := by
  intro h
  have := prime_index (by decide : Nat.Prime 2) (by simp) (dvd_of_eq F_two.symm) h
  exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr this)

lemma Xplus_not_D_odd {m : ℕ} (hm : Odd m) : ¬ (X+1 : P) ∣ D m := by
  intro h
  have h' := shift_dvd (h.trans (common_right (F m)))
  rw [shift_X_add, shift_shift] at h'
  exact X_not_odd hm h'

/-- The factor X+1 survives after division by the common part. -/
lemma extra_factor {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) :
    (X+1) * D m ∣ F m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp he
      subst m
      have he' : 3 ∣ k := by omega
      have hi := ih k (by omega) (by omega) he'
      apply (mul_dvd_mul (dvd_refl (X+1)) (D_double_hi k)).trans
      rw [F_double, show (X+1)*(X*(X+1)*D k ^ 2) = X*((X+1)*D k)^2 by ring]
      exact mul_dvd_mul (dvd_refl X) (pow_dvd_pow_of_dvd hi _)
    · exact (Xplus_prime.coprime_iff_not_dvd.mpr (Xplus_not_D_odd ho)).mul_dvd
        (Xplus_F.mpr h3) (common_left _)

lemma D_double_yes {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) :
    D (2*m) = X * (X+1) * D m ^ 2 := by
  have hn := D_ne (show 0 < 2*m by omega)
  have hi := D_double_hi m
  have hlo : X * (X+1) * D m ^ 2 ∣ F (2*m) := by
    rw [F_double, mul_assoc]
    apply mul_dvd_mul (dvd_refl X)
    rw [sq, ← mul_assoc, sq]
    exact mul_dvd_mul (extra_factor hm h3) (common_left _)
  have hro := shift_dvd hlo
  rw [map_mul, map_mul, shift_X_add, shift_X, map_pow, show shift (D m) = D m
    from common_shift _, mul_comm (X+1 : P)] at hro
  exact eq_of_divides (ne_zero_of_dvd_ne_zero (F_ne (by omega : 0 < 2*m)) hlo) hn
    (dvd_common hlo hro) hi

lemma D_double_no {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m) :
    D (2*m) = D m ^ 2 := by
  have hn : ¬ (X+1 : P) ∣ D (2*m) := by
    intro h
    have : 3 ∣ 2*m := Xplus_F.mp (h.trans (common_left _))
    omega
  have hx : ¬ (X : P) ∣ D (2*m) := by
    intro h
    apply hn
    have k := shift_dvd h
    rw [shift_X, show shift (D (2*m)) = D (2*m) from common_shift _] at k
    exact k
  have hc := (prime_X.coprime_iff_not_dvd.mpr hx).symm.mul_right
    (Xplus_prime.coprime_iff_not_dvd.mpr hn).symm
  exact eq_of_divides (pow_ne_zero _ (D_ne hm)) (D_ne (by omega)) (D_double_lo m)
    (hc.dvd_of_dvd_mul_left (D_double_hi m))

theorem degreeAt_double {m : ℕ} (hm : 0 < m) :
    degreeAt (2*m) = 2 * degreeAt m + if 3 ∣ m then 2 else 0 := by
  unfold degreeAt
  split_ifs with h
  · rw [D_double_yes hm h, natDegree_mul (mul_ne_zero X_ne_zero Xplus_prime.ne_zero)
      (pow_ne_zero _ (D_ne hm)), natDegree_mul X_ne_zero Xplus_prime.ne_zero, natDegree_pow,
        natDegree_X, natDegree_Xplus]
    omega
  · rw [D_double_no hm h, natDegree_pow, add_zero]

end LightsOutSize
end

/-! # The small translation-invariant polynomials

Write T = X(X+1). Subtracting the constant coefficient of any invariant
polynomial leaves a multiple of T with invariant quotient. Applying this
twice classifies all possibilities of degree at most five. -/

noncomputable section
namespace LightsOutSize
open Polynomial

def T : P := X * (X+1)
def Q2 : P := 1 + T
def Q4 : P := 1 + T * (1 + T)

lemma T_ne : T ≠ 0 := mul_ne_zero X_ne_zero Xplus_prime.ne_zero
lemma T_degree : T.natDegree = 2 := by
  rw [T, natDegree_mul X_ne_zero Xplus_prime.ne_zero, natDegree_X, natDegree_Xplus]
@[simp] lemma T_shift : shift T = T := by
  rw [T, map_mul, shift_X_add, shift_X, mul_comm]

lemma Q2_degree : Q2.natDegree = 2 := by
  rw [Q2, add_comm, natDegree_add_eq_left_of_natDegree_lt, T_degree]
  rw [natDegree_one, T_degree]
  omega
lemma Q2_ne : Q2 ≠ 0 := by
  intro h
  have := Q2_degree
  rw [h, natDegree_zero] at this
  omega
lemma Q4_degree : Q4.natDegree = 4 := by
  have hd : (T * Q2).natDegree = 4 := by
    rw [natDegree_mul T_ne Q2_ne, T_degree, Q2_degree]
  change (1 + T * Q2).natDegree = 4
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt, hd]
  rw [hd, natDegree_one]
  omega

lemma constant_shift (a : K) : shift (C a) = C a := by
  rcases bit a with h | h <;> simp [h]

lemma invariant_factor {p : P} (hs : shift p = p) :
    ∃ q : P, p = C (p.coeff 0) + T * q ∧ shift q = q ∧
      (q = 0 ∨ q.natDegree + 2 = p.natDegree) := by
  let c := C (p.coeff 0)
  have hsh : shift (p - c) = p - c := by rw [map_sub, hs, constant_shift]
  have hzero : X ∣ p - c := by rw [X_dvd_iff]; simp [c]
  have hone := shift_dvd hzero
  rw [shift_X, hsh] at hone
  have hc : IsCoprime (X : P) (X+1) := ⟨-1, 1, by ring⟩
  obtain ⟨q,hq⟩ : T ∣ p - c := hc.mul_dvd hzero hone
  have eq : p = c + T * q := by rw [← hq]; abel
  refine ⟨q, eq, ?_, ?_⟩
  · rw [hq, map_mul, T_shift] at hsh
    exact mul_left_cancel₀ T_ne hsh
  · by_cases hz : q = 0
    · exact Or.inl hz
    · right
      have : (T*q).natDegree = 2 + q.natDegree := by
        rw [natDegree_mul T_ne hz, T_degree]
      have hc0 : c.natDegree = 0 := natDegree_C _
      conv_rhs => rw [eq]
      rw [add_comm c, natDegree_add_eq_left_of_natDegree_lt (by omega), this, add_comm]

lemma invariant_small {p : P} (hs : shift p = p) (hd : p.natDegree ≤ 1) :
    p = C (p.coeff 0) := by
  obtain ⟨q,hq,_,h⟩ := invariant_factor hs
  have h0 : q = 0 := by rcases h with h|h; exact h; omega
  simpa only [h0, mul_zero, add_zero] using hq

lemma invariant_cases {p : P} (hs : shift p = p) (hd : p.natDegree ≤ 5)
    (hn : ¬ X ∣ p) : p = 1 ∨ p = Q2 ∨ p = Q4 ∨ p = Q2 ^ 2 := by
  obtain ⟨q,hq,hqs,hqd⟩ := invariant_factor hs
  have hp : p.coeff 0 = 1 := (bit _).resolve_left (fun h => hn (X_dvd_iff.mpr h))
  have hq3 : q.natDegree ≤ 3 := by
    rcases hqd with h|h
    · simp [h]
    · omega
  obtain ⟨r,hr,hrs,hrd⟩ := invariant_factor hqs
  have hr1 : r.natDegree ≤ 1 := by
    rcases hrd with h|h
    · simp [h]
    · omega
  have hr' := invariant_small hrs hr1
  rw [hp, map_one, hr, hr'] at hq
  rcases bit (q.coeff 0) with a|a <;> rcases bit (r.coeff 0) with b|b
  · left
    simpa [a,b] using hq
  · right; right; right
    rw [Q2, CharTwo.add_sq, one_pow, sq]
    simpa [a,b] using hq
  · right; left
    simpa [a,b,Q2] using hq
  · right; right; left
    simpa [a,b,Q4] using hq

lemma F_four : F 4 = X^3 := by
  rw [F_double 2, F_two]
  ring
lemma F_five : F 5 = Q2 ^ 2 := by
  rw [F_odd 2, F_step 1, F_one, F_two, Q2, T]
  ring
lemma F_eight : F 8 = X^7 := by
  rw [F_double 4, F_four]
  ring
lemma two_zero : (2 : P) = 0 := by exact CharP.cast_eq_zero _ 2
lemma F_seventeen : Q4 ^ 2 ∣ F 17 := by
  rw [F_odd 8]
  apply pow_dvd_pow_of_dvd
  refine ⟨X^4 + X^3 + X^2 + X + 1, ?_⟩
  have h4 : Q4 = 1 + X + X^4 := by
    rw [Q4, T, mul_add, mul_one, ← sq, mul_pow, CharTwo.add_sq, one_pow]
    ring_nf
    simp [two_zero]
  have h3 : (3 : P) = 1 := by rw [show (3 : P) = 2+1 by norm_num, two_zero, zero_add]
  rw [F_odd 4, F_five, F_four, F_eight, Q2, T, h4, CharTwo.add_sq,
    CharTwo.add_sq, one_pow, mul_pow, CharTwo.add_sq, one_pow, CharTwo.add_sq, one_pow]
  ring_nf
  simp [two_zero,h3]

lemma Q4_lower {m : ℕ} (hm : 0 < m) (h17 : 17 ∣ m) : 8 ≤ degreeAt m := by
  have h : Q4^2 ∣ F m := F_seventeen.trans (F_dvd h17)
  have hs := shift_dvd h
  have he : shift Q4 = Q4 := by simp [Q4]
  rw [map_pow, he] at hs
  have hd := natDegree_le_of_dvd (dvd_common h hs) (D_ne hm)
  rw [natDegree_pow, Q4_degree] at hd
  exact hd

lemma no_repeat {m : ℕ} (hm : Odd m) (hd : (Q2 ^ 2)^2 ∣ F m) : False := by
  have h10 : (Q2 ^ 2)^2 ∣ F 10 := by
    rw [F_double 5, F_five]
    exact dvd_mul_left _ _
  have hg := F_gcd h10 hd
  have hg5 : (10 : ℕ).gcd m ∣ 5 := by
    have h := Nat.gcd_dvd_left 10 m
    have h' := Nat.gcd_dvd_right 10 m
    have hpos := Nat.gcd_pos_of_pos_left m (show 0 < 10 by decide)
    have hle := Nat.le_of_dvd (show 0 < 10 by decide) h
    rw [Nat.odd_iff] at hm
    generalize Nat.gcd 10 m = a at *
    interval_cases a <;> norm_num at * <;> omega
  have hdeg := natDegree_le_of_dvd (hg.trans (F_dvd hg5)) (F_ne (by decide : 0 < 5))
  rw [natDegree_pow, natDegree_pow, Q2_degree, (F_degree 4).2] at hdeg
  omega

lemma odd_classification {m : ℕ} (hm : Odd m) (hd : degreeAt m ≤ 10) :
    degreeAt m = 0 ∨ (degreeAt m = 4 ∧ 5 ∣ m) ∨ (degreeAt m = 8 ∧ 17 ∣ m) := by
  obtain ⟨k,hk⟩ := hm
  subst m
  let p := common (F (k+1) + F k)
  have eq : degreeAt (2*k+1) = 2*p.natDegree := by
    rw [degreeAt, odd_degree, natDegree_pow]
  have hdiv : p^2 ∣ F (2*k+1) := by rw [← odd_degree]; exact common_left _
  have hn : ¬ X ∣ p := by
    intro h
    exact X_not_odd (show Odd (2*k+1) from ⟨k,rfl⟩)
      ((dvd_pow h (by decide : (2:ℕ) ≠ 0)).trans hdiv)
  rcases invariant_cases (show shift p = p from common_shift _) (by omega) hn with h|h|h|h
  · left
    rw [eq, h, natDegree_one, mul_zero]
  · right; left
    rw [h] at hdiv
    refine ⟨by rw [eq, h, Q2_degree], ?_⟩
    exact prime_index (by decide : Nat.Prime 5) (by rw [natDegree_pow, Q2_degree]; decide)
      (dvd_of_eq F_five.symm) hdiv
  · right; right
    rw [h] at hdiv
    refine ⟨by rw [eq, h, Q4_degree], ?_⟩
    exact prime_index (by decide : Nat.Prime 17) (by rw [natDegree_pow, Q4_degree]; decide)
      F_seventeen hdiv
  · rw [h] at hdiv
    exact (no_repeat ⟨k,rfl⟩ hdiv).elim

end LightsOutSize
end

/-! # Exact open-grid recurrence

Coordinates for padded vectors start at one. Entries at zero and n+1
are zero. The only information about the board used here is the toggle
matrix defined in the original problem. -/

noncomputable section
namespace LightsOutSize
open Polynomial OMA.S_oeis_a353071
abbrev Row (n : ℕ) := Fin n → K
abbrev Board (n : ℕ) := Cell n → K
abbrev Quiet (n : ℕ) := (toggleMatrix n).toLin'.ker

variable {n : ℕ}

def readAt {α : Type} [Zero α] (v : Fin n → α) : ℕ → α
  | 0 => 0
  | j+1 => if h : j < n then v ⟨j,h⟩ else 0

@[simp] lemma readAt_zero {α : Type} [Zero α] (v : Fin n → α) : readAt v 0 = 0 := rfl

@[simp] lemma readAt_in {α : Type} [Zero α] (v : Fin n → α) (j : Fin n) :
    readAt v (j.val+1) = v j := by simp [readAt]

@[simp] lemma readAt_end {α : Type} [Zero α] (v : Fin n → α) :
    readAt v (n+1) = 0 := by simp [readAt]

lemma readAt_sum (v : Row n) (j : ℕ) :
    readAt v j = ∑ k : Fin n, if k.val + 1 = j then v k else 0 := by
  cases j with
  | zero => simp
  | succ j =>
    by_cases h : j < n
    · let i : Fin n := ⟨j,h⟩
      have eq (k : Fin n) : k.val+1 = j+1 ↔ k = i := by simp [i, Fin.ext_iff]
      simp_rw [eq]
      simp [readAt,h,i]
    · have ne (k : Fin n) : k.val ≠ j := by omega
      simp [readAt,h,ne]

def rows (q : Board n) := readAt (fun i j => q (i,j))
def pad (q : Board n) (i j : ℕ) := readAt (rows q i) j

lemma pad_sum (q : Board n) (i j : ℕ) :
    pad q i j = ∑ c : Cell n, if c.1.val+1=i ∧ c.2.val+1=j then q c else 0 := by
  rw [Fintype.sum_prod_type]
  have he (r : Fin n) :
      (∑ s : Fin n, if (r,s).1.val+1=i ∧ (r,s).2.val+1=j then q (r,s) else 0) =
        if r.val+1=i then readAt (fun s => q (r,s)) j else 0 := by
    by_cases h : r.val+1=i <;> simp [h,readAt_sum]
  simp_rw [he]
  rw [← readAt_sum (fun r => readAt (fun s => q (r,s)) j) i]
  cases i with
  | zero => simp [pad,rows,readAt_sum]
  | succ i =>
    by_cases h : i < n
    · simp [pad,rows,readAt,h]
    · cases j <;> simp [pad,rows,readAt,h]

/- The five terms are disjoint even at the extreme rows and columns.
A missing neighbor contributes zero. -/
set_option maxHeartbeats 800000 in
lemma toggle_eq_padded (q : Board n) (i j : Fin n) :
    (toggleMatrix n).mulVec q (i,j) =
      pad q (i.val+2) (j.val+1) +
       ((pad q (i.val+1) j.val + pad q (i.val+1) (j.val+2)) +
        pad q (i.val+1) (j.val+1) + pad q i.val (j.val+1)) := by
  simp only [Matrix.mulVec, dotProduct, toggleMatrix, pad_sum, ← Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp only [Nat.dist] at * <;> first | omega | simp

def path (n : ℕ) : Module.End K (Row n) where
  toFun v j := readAt v j.val + readAt v (j.val+2)
  map_add' v w := by
    funext j
    have he (i : ℕ) : readAt (v+w) i = readAt v i + readAt w i := by
      cases i with
      | zero => simp
      | succ i => simp only [readAt]; split_ifs <;> simp
    simp only [Pi.add_apply, he]
    abel
  map_smul' a v := by
    funext j
    have he (i : ℕ) : readAt (a • v) i = a • readAt v i := by
      cases i with
      | zero => simp
      | succ i => simp only [readAt]; split_ifs <;> simp
    simp only [Pi.smul_apply, he, RingHom.id_apply, smul_add]

lemma path_apply (v : Row n) (j : Fin n) :
    path n v j = readAt v j.val + readAt v (j.val+2) := rfl

lemma quiet_iff_rows (q : Board n) :
    (toggleMatrix n).mulVec q = 0 ↔
    ∀ i : Fin n, rows q (i.val+2) =
      (path n + 1) (rows q (i.val+1)) + rows q i.val := by
  rw [funext_iff, Prod.forall]
  simp only [toggle_eq_padded, Pi.zero_apply, CharTwo.add_eq_zero, pad, readAt_in,
    funext_iff, Pi.add_apply, LinearMap.add_apply, Module.End.one_apply, path_apply]

end LightsOutSize
end

/-! # From quiet boards to functionals on the boundary quotient

Taking the first coordinate after applying a path polynomial to the
first row gives a functional. Both boundary polynomials annihilate it,
so the functional factors through their gcd. -/

noncomputable section
namespace LightsOutSize
open Polynomial OMA.S_oeis_a353071

abbrev Boundary (n : ℕ) := AdjoinRoot (D (n+1))
abbrev Functional (n : ℕ) := Boundary n →ₗ[K] K
abbrev residue (n : ℕ) := AdjoinRoot.mk (D (n+1))
abbrev op (n : ℕ) : P →ₐ[K] Module.End K (Row n) := aeval (path n)

variable {n : ℕ}

lemma read_path (hn : 0 < n) (i : ℕ) (hi : i ≤ n+1) (v : Row n) :
    op n (F i) v ⟨0,hn⟩ = readAt v i := by
  induction i using Nat.twoStepInduction generalizing v with
  | zero => simp
  | one => simp [readAt,hn]
  | more i h k =>
    have lt : i < n := by omega
    rw [F_step i, mul_comm X, map_add, map_mul, show op n X = path n from aeval_X _,
        LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, k (by omega), h (by omega)]
    rw [readAt_in (path n v) (⟨i,lt⟩ : Fin n), path_apply]
    change readAt v i + readAt v (i+2) + readAt v i = _
    rw [add_comm (readAt v i), add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma chase (q : Quiet n) (i : ℕ) (hi : i ≤ n+1) :
    op n (shift (F i)) (rows q.val 1) = rows q.val i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [rows]
  | one => simp
  | more i h k =>
    have lt : i < n := by omega
    rw [F_step i, map_add, map_mul, shift_X, map_add, map_mul, map_add, map_one,
        show op n X = path n from aeval_X _, LinearMap.add_apply, Module.End.mul_apply,
        k (by omega), h (by omega)]
    exact ((quiet_iff_rows q.val).mp q.property ⟨i,lt⟩).symm

def observe (hn : 0 < n) (q : Quiet n) : P →ₗ[K] K where
  toFun p := op n p (rows q.val 1) ⟨0,hn⟩
  map_add' p r := by rw [map_add]; rfl
  map_smul' a p := by rw [map_smul]; rfl

lemma observe_eq (hn : 0 < n) (q : Quiet n) (p : P) :
    observe hn q p = op n p (rows q.val 1) ⟨0,hn⟩ := rfl

lemma observe_annihilates (hn : 0 < n) (q : Quiet n) {p : P} (h : D (n+1) ∣ p) :
    observe hn q p = 0 := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨a,b,hb⟩ := common_bezout (F (n+1))
  rw [D, hb, add_mul, mul_assoc, mul_assoc, mul_comm (shift (F (n+1))), map_add,
      observe_eq, observe_eq]
  simp only [map_mul, Module.End.mul_apply]
  rw [read_path hn _ (le_refl _), readAt_end, chase q _ (le_refl _)]
  simp [rows]

lemma boundary_monic (n : ℕ) : (D (n+1)).Monic :=
  monic_of_nonzero (D_ne (Nat.succ_pos _))

def fromBoard (hn : 0 < n) (q : Quiet n) : Functional n :=
  (observe hn q).comp (AdjoinRoot.modByMonicHom (boundary_monic n))

lemma fromBoard_residue (hn : 0 < n) (q : Quiet n) (p : P) :
    fromBoard hn q (residue n p) = observe hn q p := by
  rw [fromBoard, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  exact observe_annihilates hn q (AdjoinRoot.mk_eq_mk.mp
    (AdjoinRoot.mk_leftInverse (boundary_monic n) (residue n p)))

lemma fromBoard_cell (hn : 0 < n) (q : Quiet n) (i j : Fin n) :
    fromBoard hn q (residue n (F (j.val+1) * shift (F (i.val+1)))) = q.val (i,j) := by
  rw [fromBoard_residue, observe_eq, map_mul, Module.End.mul_apply, chase q _ (by omega),
      read_path hn _ (by omega), readAt_in]
  simp [rows]

end LightsOutSize
end

/-! # The nullity formula, including both directions

An arbitrary linear functional on the boundary quotient gives a quiet
board. The first row determines the entire functional, and the first-row
observation constructed in Chase recovers every quiet board. -/

noncomputable section
namespace LightsOutSize
open Polynomial OMA.S_oeis_a353071

variable {n : ℕ}

def entry (f : Functional n) (i j : ℕ) : K :=
  f (residue n (F j * shift (F i)))

def realize (f : Functional n) (c : Cell n) := entry f (c.1.val+1) (c.2.val+1)

lemma residue_left (n : ℕ) : residue n (F (n+1)) = 0 :=
  AdjoinRoot.mk_eq_zero.mpr (common_left _)
lemma residue_right (n : ℕ) : residue n (shift (F (n+1))) = 0 :=
  AdjoinRoot.mk_eq_zero.mpr (common_right _)

lemma sample_read {α : Type} [Zero α] (g : ℕ → α) (h0 : g 0 = 0) (hn : g (n+1) = 0)
    (i : ℕ) (hi : i ≤ n+1) :
    readAt (fun j : Fin n => g (j.val+1)) i = g i := by
  cases i with
  | zero => simp [h0]
  | succ i =>
    by_cases h : i < n
    · simp [readAt,h]
    · have : i = n := by omega
      subst i
      simp [hn]

lemma pad_realize (f : Functional n) (i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) :
    pad (realize f) i j = entry f i j := by
  have hr : rows (realize f) i = fun c : Fin n => entry f i (c.val+1) := by
    change readAt (fun r : Fin n => fun c : Fin n => entry f (r.val+1) (c.val+1)) i = _
    refine sample_read (n:=n) (α:=Row n) (fun r c => entry f r (c.val+1)) ?_ ?_ i hi
    · funext c
      simp [entry]
    · funext c
      simp only [entry, map_mul, residue_right, mul_zero, map_zero, Pi.zero_apply]
  rw [pad,hr]
  refine sample_read (n:=n) (α:=K) (entry f i) ?_ ?_ j hj
  · simp [entry]
  · simp only [entry, map_mul, residue_left, zero_mul, map_zero]

lemma F_adjacent (i : ℕ) : F i + F (i+2) = X * F (i+1) := by
  rw [F_step, add_comm (X*_ : P), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

lemma entry_recurrence (f : Functional n) (i j : ℕ) :
    entry f (i+2) (j+1) = (entry f (i+1) j + entry f (i+1) (j+2)) +
      entry f (i+1) (j+1) + entry f i (j+1) := by
  unfold entry
  simp only [← map_add]
  congr 2
  rw [← add_mul, F_adjacent, F_step i, map_add, map_mul, shift_X]
  ring

lemma realize_quiet (f : Functional n) : (toggleMatrix n).mulVec (realize f) = 0 := by
  funext ⟨i,j⟩
  rw [toggle_eq_padded, Pi.zero_apply, CharTwo.add_eq_zero]
  simp (disch := omega) only [pad_realize]
  exact entry_recurrence f _ _

def toBoard (n : ℕ) : Functional n →ₗ[K] Quiet n where
  toFun f := ⟨realize f, realize_quiet f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toBoard_surjective (hn : 0 < n) : Function.Surjective (toBoard n) := by
  intro q
  refine ⟨fromBoard hn q, Subtype.ext ?_⟩
  funext ⟨i,j⟩
  exact fromBoard_cell hn q i j

lemma toBoard_injective (hn : 0 < n) : Function.Injective (toBoard n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have first (j : ℕ) (hj : j ≤ n+1) : f (residue n (F j)) = 0 := by
    have hq : realize f = 0 := congrArg Subtype.val hf
    have he := pad_realize f 1 j (by omega) hj
    rw [hq, entry, F_one, map_one, mul_one] at he
    rw [← he, pad_sum]
    simp
  have all (p : P) : ∀ j : ℕ, j ≤ n+1 → f (residue n (p * F j)) = 0 := by
    induction p using Polynomial.induction_on with
    | C a =>
      intro j hj
      rcases bit a with h | h
      · simp [h]
      · simpa only [h, map_one, one_mul] using first j hj
    | add p q hp hq =>
      intro j hj
      rw [add_mul, map_add, map_add, hp j hj, hq j hj, add_zero]
    | monomial t a ih =>
      intro j hj
      by_cases he : j = n+1
      · rw [he,map_mul,residue_left,mul_zero,map_zero]
      cases j with
      | zero => simp
      | succ j =>
        rw [pow_succ, ← mul_assoc, mul_assoc (C a * X ^ t), ← F_adjacent,
          mul_add, map_add, map_add, ih j (by omega), ih (j+2) (by omega), add_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  simpa only [F_one, mul_one, LinearMap.zero_apply] using all p 1 (by omega)

/-- For every positive board side, nullity is the degree of the gcd of
the two boundary polynomials. No assumption on nullity is needed. -/
theorem nullity_eq_degreeAt (hn : 0 < n) : nullity n = degreeAt (n+1) := by
  let e := LinearEquiv.ofBijective (toBoard n) ⟨toBoard_injective hn, toBoard_surjective hn⟩
  let pb := AdjoinRoot.powerBasis (D_ne (Nat.succ_pos n))
  let : Module.Finite K (Boundary n) := Module.Finite.of_basis pb.basis
  change Module.finrank K (Quiet n) = _
  rw [← e.finrank_eq]
  change Module.finrank K (Boundary n →ₗ[K] K) = _
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one, pb.finrank]
  exact AdjoinRoot.powerBasis_dim _

end LightsOutSize
end

/-! # Index reflection in a multiple of a base grid

Every zero boundary of the binary recurrence is an axis of reflection.
An index at a seam between tiles is zero. All other indices correspond
to exactly one base coordinate in exactly one reflected tile. -/

noncomputable section
namespace LightsOutSize
open Polynomial OMA.S_oeis_a353071

lemma reflected (l s : ℕ) (hs : s ≤ l) : F l ∣ F (l+s) + F (l-s) := by
  induction s using Nat.twoStepInduction with
  | zero => simp [CharTwo.add_self_eq_zero]
  | one =>
    have h : F (l+1) = X * F l + F (l-1) := by
      simpa only [show l-1+2=l+1 by omega, show l-1+1=l by omega] using F_step (l-1)
    rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact dvd_mul_left _ _
  | more s h k =>
    have he : F (l-s) = X * F (l-(s+1)) + F (l-(s+2)) := by
      simpa only [show l-(s+2)+2=l-s by omega,
        show l-(s+2)+1=l-(s+1) by omega] using F_step (l-(s+2))
    have eq : F (l+(s+2)) + F (l-(s+2)) =
        X * (F (l+(s+1)) + F (l-(s+1))) + (F (l+s) + F (l-s)) := by
      rw [← add_assoc l s 2, ← add_assoc l s 1, F_step (l+s), he]
      ring_nf
      simp [two_zero]
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right (k (by omega)) _) (h (by omega))

def folded (l t a : ℕ) := if Even t then a else l-a

lemma fold_index (l t a : ℕ) (ha : a ≤ l) :
    F l ∣ F (l*t+a) + F (folded l t a) := by
  induction t generalizing a with
  | zero => simp [folded, CharTwo.add_self_eq_zero]
  | succ t ih =>
    have h0 : F l ∣ F (l*(t+1)) := F_dvd (dvd_mul_right _ _)
    have hr := h0.trans (reflected (l*(t+1)) a (by rw [Nat.mul_succ]; omega))
    rw [show l*(t+1)-a=l*t+(l-a) by rw [Nat.mul_succ]; omega] at hr
    have h := dvd_add hr (ih (l-a) (by omega))
    have he : folded l t (l-a) = folded l (t+1) a := by
      simp only [folded, Nat.even_add_one]
      split_ifs <;> omega
    rw [add_assoc, ← add_assoc (F (l*t+(l-a))), CharTwo.add_self_eq_zero,
        zero_add, he] at h
    exact h

variable {n b k : ℕ}

def mirror (t : Fin k) (i : Fin b) := if Even t.val then i else i.rev

@[simp] lemma mirror_twice (t : Fin k) (i : Fin b) : mirror t (mirror t i) = i := by
  by_cases h : Even t.val <;> simp [mirror,h]

def locate (size : n+1 = (b+1)*k) (t : Fin k) (i : Fin b) : Fin n :=
  ⟨(b+1)*t.val + (mirror t i).val, by
    have h := Nat.mul_le_mul_left (b+1) (show t.val+1 ≤ k from t.isLt)
    rw [Nat.mul_succ, ← size] at h
    omega⟩

lemma locate_lt (size : n+1 = (b+1)*k) {t u : Fin k} (i j : Fin b) (htu : t < u) :
    (locate size t i).val < (locate size u j).val := by
  have h := Nat.mul_le_mul_left (b+1) (show t.val+1 ≤ u.val from htu)
  rw [Nat.mul_succ] at h
  simp only [locate]
  omega

lemma locate_inj (size : n+1 = (b+1)*k) {t u : Fin k} {i j : Fin b}
    (h : locate size t i = locate size u j) : t = u ∧ i = j := by
  have ht : t = u := by
    rcases lt_trichotomy t u with hlt|he|hgt
    · have hv := locate_lt size i j hlt
      rw [h] at hv
      omega
    · exact he
    · have hv := locate_lt size j i hgt
      rw [h] at hv
      omega
  subst u
  have hv := congrArg Fin.val h
  simp only [locate, Nat.add_left_cancel_iff] at hv
  exact ⟨rfl, by simpa using congrArg (mirror t) (Fin.ext hv)⟩

lemma locate_cover (size : n+1 = (b+1)*k) (j : Fin n) :
    b+1 ∣ j.val+1 ∨ ∃ (t : Fin k) (i : Fin b), locate size t i = j := by
  have hd := Nat.div_add_mod j.val (b+1)
  have hr : j.val % (b+1) < b+1 := Nat.mod_lt j.val (Nat.succ_pos b)
  by_cases h : j.val % (b+1) = b
  · left
    refine ⟨j.val / (b+1) + 1, ?_⟩
    rw [Nat.mul_succ]
    omega
  · right
    have ht : j.val / (b+1) < k := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos b), Nat.mul_comm, ← size]
      omega
    let t : Fin k := ⟨_,ht⟩
    let i : Fin b := ⟨j.val%(b+1),by omega⟩
    refine ⟨t, mirror t i, Fin.ext ?_⟩
    simp only [locate,mirror_twice,t,i]
    exact hd

def tile (size : n+1 = (b+1)*k) : (Cell k × Cell b) ↪ Cell n where
  toFun p := (locate size p.1.1 p.2.1, locate size p.1.2 p.2.2)
  inj' := by
    rintro ⟨⟨t,u⟩,i,j⟩ ⟨⟨v,w⟩,x,y⟩ h
    obtain ⟨rfl,rfl⟩ := locate_inj size (congrArg Prod.fst h)
    obtain ⟨rfl,rfl⟩ := locate_inj size (congrArg Prod.snd h)
    rfl

lemma tile_cover (size : n+1 = (b+1)*k) (c : Cell n) (h : c ∉ Set.range (tile size)) :
    b+1 ∣ c.1.val+1 ∨ b+1 ∣ c.2.val+1 := by
  rcases locate_cover size c.1 with h1 | ⟨t,i,hi⟩
  · exact Or.inl h1
  rcases locate_cover size c.2 with h2 | ⟨u,j,hj⟩
  · exact Or.inr h2
  exact (h ⟨((t,u),(i,j)), Prod.ext hi hj⟩).elim

lemma F_locate (size : n+1 = (b+1)*k) (t : Fin k) (i : Fin b) :
    F (b+1) ∣ F ((locate size t i).val+1) + F (i.val+1) := by
  have h := fold_index (b+1) t.val ((mirror t i).val+1) (by omega)
  have he : folded (b+1) t.val ((mirror t i).val+1) = i.val+1 := by
    unfold folded mirror
    split_ifs <;> simp only [Fin.val_rev]
    omega
  rw [he, ← add_assoc] at h
  exact h

end LightsOutSize
end

/-! # Transport the entire quiet space

The base gcd divides the larger gcd. If the larger nullity is no greater
than the base degree they agree, and every quiet board on either grid can
be transported through the same polynomial functional. -/

noncomputable section
namespace LightsOutSize
open Polynomial OMA.S_oeis_a353071

variable {n b k : ℕ}

def copies {α : Type} (e : (Cell k × Cell b) ↪ Cell n) (g : Cell b → α) (z : α) :
    Cell n → α := Function.extend e (fun p => g p.2) (fun _ => z)

@[simp] lemma copies_on {α : Type} (e : (Cell k × Cell b) ↪ Cell n)
    (g : Cell b → α) (z : α) (p : Cell k × Cell b) : copies e g z (e p) = g p.2 :=
  e.injective.extend_apply _ _ _

lemma copies_off {α : Type} (e : (Cell k × Cell b) ↪ Cell n) (g : Cell b → α)
    (z : α) (c : Cell n) (hc : c ∉ Set.range e) : copies e g z c = z :=
  Function.extend_apply' _ _ _ hc

structure Repeats (e : (Cell k × Cell b) ↪ Cell n) : Prop where
  up : ∀ q : Board b, LightsOutBridge.Quiet q → LightsOutBridge.Quiet (copies e q 0)
  down : ∀ q : Board n, LightsOutBridge.Quiet q →
    ∃ p : Board b, LightsOutBridge.Quiet p ∧ q = copies e p 0

lemma residue_locate (size : n+1 = (b+1)*k) (t : Fin k) (i : Fin b) :
    residue b (F ((locate size t i).val+1)) = residue b (F (i.val+1)) ∧
    residue b (shift (F ((locate size t i).val+1))) = residue b (shift (F (i.val+1))) := by
  have h := F_locate size t i
  have hs := shift_dvd h
  rw [map_add] at hs
  constructor
  · apply AdjoinRoot.mk_eq_mk.mpr
    rw [CharTwo.sub_eq_add]
    exact (common_left _).trans h
  · apply AdjoinRoot.mk_eq_mk.mpr
    rw [CharTwo.sub_eq_add]
    exact (common_right _).trans hs

lemma realize_copies (size : n+1 = (b+1)*k) (f : Functional n) (g : Functional b)
    (hg : ∀ p : P, f (residue n p) = g (residue b p)) :
    realize f = copies (tile size) (realize g) 0 := by
  funext c
  by_cases hc : c ∈ Set.range (tile size)
  · obtain ⟨⟨⟨t,u⟩,i,j⟩,rfl⟩ := hc
    rw [copies_on]
    change entry f ((locate size t i).val+1) ((locate size u j).val+1) = entry g (i.val+1) (j.val+1)
    rw [entry, entry, hg, map_mul, (residue_locate size t i).2, (residue_locate size u j).1,
      map_mul (residue b)]
  · rw [copies_off _ _ _ _ hc, realize, entry, hg, map_mul]
    rcases tile_cover size c hc with h | h
    · have hz : residue b (shift (F (c.1.val+1))) = 0 :=
        AdjoinRoot.mk_eq_zero.mpr ((common_right _).trans (shift_dvd (F_dvd h)))
      rw [hz, mul_zero, map_zero]
    · have hz : residue b (F (c.2.val+1)) = 0 :=
        AdjoinRoot.mk_eq_zero.mpr ((common_left _).trans (F_dvd h))
      rw [hz, zero_mul, map_zero]

lemma represent {a : Board n} (hn : 0 < n) (ha : LightsOutBridge.Quiet a) :
    ∃ f : Functional n, realize f = a := by
  refine ⟨fromBoard hn ⟨a,ha⟩, ?_⟩
  funext ⟨i,j⟩
  exact fromBoard_cell hn ⟨a,ha⟩ i j

lemma same_functional (hd : D (n+1) = D (b+1)) :
    ∀ f : Functional n, ∃ g : Functional b, ∀ p : P, f (residue n p) = g (residue b p) := by
  unfold Functional Boundary residue
  rw [hd]
  exact fun f => ⟨f,fun _ => rfl⟩

theorem repeats_of_size (hb : 0 < b) (size : n+1 = (b+1)*k)
    (hd : nullity n ≤ degreeAt (b+1)) : Repeats (tile size) := by
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at size
    omega
  have hn : 0 < n := by
    have ht := Nat.mul_le_mul_left (b+1) (show 1 ≤ k from hk)
    rw [mul_one, ← size] at ht
    omega
  rw [nullity_eq_degreeAt hn] at hd
  have he : D (n+1) = D (b+1) :=
    eq_of_monic_of_dvd_of_natDegree_le (boundary_monic b) (boundary_monic n)
      (D_mono ⟨k,size⟩) hd
  constructor
  · intro q hq
    obtain ⟨g,rfl⟩ := represent hb hq
    obtain ⟨f,hf⟩ := same_functional he.symm g
    rw [← realize_copies size f g (fun p => (hf p).symm)]
    exact realize_quiet f
  · intro q hq
    obtain ⟨f,rfl⟩ := represent hn hq
    obtain ⟨g,hg⟩ := same_functional he f
    exact ⟨realize g, realize_quiet g, realize_copies size f g hg⟩

end LightsOutSize
end

/-! # A sharp lower bound under an odd number of repeats

Keep a worst coset on one tile. On the other tiles pair each movable
press with its complement. All sites fixed by every quiet board, including
the seams, can be pressed in every tile. -/

noncomputable section
namespace LightsOutSize
open OMA.S_oeis_a353071
open LightsOutBridge (bitWeight weight_eq_sum le_worstCost_of_quiet)

variable {n b k j : ℕ}

def seams (n b k : ℕ) := n^2 - k^2 * b^2
def extra (n b k j f : ℕ) := seams n b k + j * (b^2 + f)

lemma card_cells (n : ℕ) : Fintype.card (Cell n) = n^2 := by simp [Cell,sq]

lemma area_eq (e : (Cell k × Cell b) ↪ Cell n) :
    n^2 = seams n b k + k^2 * b^2 := by
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_prod,card_cells,card_cells,card_cells] at h
  exact (Nat.sub_add_cancel h).symm

lemma tile_sum (e : (Cell k × Cell b) ↪ Cell n) (f : Cell n → ℕ)
    (z : ℕ) (hz : ∀ c, c ∉ Set.range e → f c = z) :
    ∑ c, f c = seams n b k * z + ∑ t : Cell k, ∑ c : Cell b, f (e (t,c)) := by
  rw [← Finset.sum_compl_add_sum (Finset.univ.map e) f, Finset.sum_map, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_card_nsmul (b := z), Finset.card_compl, Finset.card_map, Finset.card_univ,
      card_cells n, Fintype.card_prod, card_cells, card_cells, smul_eq_mul]
  · rfl
  intro c hc
  exact hz c (by simpa only [Finset.mem_compl, Finset.mem_map, Finset.mem_univ,
    true_and, Set.mem_range] using hc)

lemma has_worst (b : ℕ) : ∃ a : Board b, ∀ q : Board b, LightsOutBridge.Quiet q →
    worstCost b ≤ weight (a + q) := by
  unfold worstCost
  generalize h : (fun a : Cell b → ZMod 2 =>
    sInf {k : ℕ | ∃ y : Cell b → ZMod 2,
      (toggleMatrix b).mulVec y = (toggleMatrix b).mulVec a ∧ weight y = k}) = f
  obtain ⟨a,ha⟩ := Nat.sSup_mem (Set.range_nonempty f) (Set.finite_range f).bddAbove
  refine ⟨a, fun q hq => ?_⟩
  rw [← ha, ← h]
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨a+q, by rw [Matrix.mulVec_add, show (toggleMatrix b).mulVec q = 0 from hq, add_zero], rfl⟩

def frozen (s : Finset (Cell b)) : Prop :=
  ∀ q : Board b, LightsOutBridge.Quiet q → ∀ c ∈ s, q c = 0

lemma balanced (t : Finset (Cell k)) (ht : t.card = j) (hk : k^2 = 2*j+1) (x y : K) :
    (∑ u : Cell k, bitWeight ((if u ∈ t then x+1 else x) + y)) = j + bitWeight (x+y) := by
  let f := fun u : Cell k => bitWeight ((if u ∈ t then x+1 else x) + y)
  have h1 : ∑ u ∈ t, f u = j * bitWeight (x+1+y) := by
    rw [Finset.sum_eq_card_nsmul (b := bitWeight (x+1+y)), ht, smul_eq_mul]
    intro u hu
    simp [f,hu]
  have h2 : ∑ u ∈ tᶜ, f u = (j+1) * bitWeight (x+y) := by
    rw [Finset.sum_eq_card_nsmul (b := bitWeight (x+y)), Finset.card_compl, card_cells,
      ht, hk, show 2*j+1-j=j+1 by omega, smul_eq_mul]
    intro u hu
    simp [f, Finset.mem_compl.mp hu]
  change ∑ u, f u = _
  rw [← Finset.sum_add_sum_compl t, h1, h2, add_mul, one_mul, ← add_assoc, ← mul_add,
      show bitWeight (x+1+y) + bitWeight (x+y) = 1 from
        (by decide : ∀ x y : K, bitWeight (x+1+y) + bitWeight (x+y) = 1) x y, mul_one]

lemma lower_repeated (e : (Cell k × Cell b) ↪ Cell n) (r : Repeats e)
    (hk : k^2 = 2*j+1) (s : Finset (Cell b)) (hs : frozen s) :
    worstCost b + extra n b k j s.card ≤ worstCost n := by
  obtain ⟨a,ha⟩ := has_worst b
  obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Cell k)) (n:=j) (by rw [Finset.card_univ,card_cells,hk]; omega)
  let fill := fun p : Cell k × Cell b =>
    if p.2 ∈ s then (1:K) else if p.1 ∈ t then a p.2 + 1 else a p.2
  let u : Board n := Function.extend e fill (fun _ => 1)
  apply le_worstCost_of_quiet
  refine ⟨u, ?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := r.down q hq
  have off : ∀ c, c ∉ Set.range e → bitWeight ((u + copies e p 0) c) = 1 := by
    intro c hc
    rw [Pi.add_apply, copies_off _ _ _ _ hc, add_zero]
    unfold u
    rw [Function.extend_apply' _ _ _ hc]
    decide
  have hv (c : Cell b) : bitWeight ((a+p) c) + j + (if c ∈ s then j else 0) ≤
      ∑ v : Cell k, bitWeight ((u + copies e p 0) (e (v,c))) := by
    simp only [Pi.add_apply, u, e.injective.extend_apply, copies_on, fill]
    by_cases hc : c ∈ s
    · rw [hs p hp c hc, add_zero, if_pos hc]
      simp only [if_pos hc, add_zero, show bitWeight 1 = 1 by decide,
        Finset.sum_const, Finset.card_univ, card_cells, smul_eq_mul, mul_one, hk]
      have hbit : bitWeight (a c) ≤ 1 := by unfold bitWeight; split <;> decide
      omega
    · simp only [if_neg hc, add_zero]
      rw [balanced t ht hk, add_comm]
  have htiled := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hv c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← weight_eq_sum,
    Finset.sum_const, Finset.card_univ, card_cells, smul_eq_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul] at htiled
  rw [weight_eq_sum, tile_sum e _ 1 off, mul_one, Finset.sum_comm]
  have ha' := ha p hp
  rw [extra,mul_add, mul_comm j (b^2), mul_comm j s.card]
  omega

end LightsOutSize
end

/-! # Counting copied cells and averaging

There are k² copies of each base site. All remaining cells are seams
on which a quiet board vanishes. -/

noncomputable section
namespace LightsOutSize
open OMA.S_oeis_a353071
open LightsOutBridge (bitWeight columnBound worstCost_le_of_columns)
open LightsOutBridge.Walsh (fiber)

variable {n b k j v : ℕ}

lemma const_tile_sum (e : (Cell k × Cell b) ↪ Cell n)
    (f : Cell n → ℕ) (g : Cell b → ℕ) (z : ℕ)
    (h : ∀ p, f (e p) = g p.2) (hz : ∀ c, c ∉ Set.range e → f c = z) :
    ∑ c, f c = seams n b k * z + k^2 * ∑ c, g c := by
  rw [tile_sum e f z hz]
  simp only [h, Finset.sum_const, Finset.card_univ, card_cells, smul_eq_mul]

def fixedCopies (e : (Cell k × Cell b) ↪ Cell n) (s : Finset (Cell b)) :=
  Finset.univ.filter (fun c => copies e (fun x => decide (x ∈ s)) true c = true)

@[simp] lemma fixedCopies_on (e : (Cell k × Cell b) ↪ Cell n) (s : Finset (Cell b))
    (p : Cell k × Cell b) : e p ∈ fixedCopies e s ↔ p.2 ∈ s := by
  simp [fixedCopies]

lemma fixedCopies_off (e : (Cell k × Cell b) ↪ Cell n) (s : Finset (Cell b))
    (c : Cell n) (hc : c ∉ Set.range e) : c ∈ fixedCopies e s := by
  simp [fixedCopies,copies_off _ _ _ _ hc]

lemma fixedCopies_card (e : (Cell k × Cell b) ↪ Cell n) (s : Finset (Cell b)) :
    (fixedCopies e s).card = seams n b k + k^2*s.card := by
  let f := fun c => if c ∈ fixedCopies e s then 1 else 0
  let g := fun c => if c ∈ s then 1 else 0
  have h := const_tile_sum e f g 1 (by intro p; simp [f,g])
    (by intro c hc; simp [f,fixedCopies_off _ _ _ hc])
  simpa [f,g] using h

lemma fiber_copies_card (e : (Cell k × Cell b) ↪ Cell n)
    (tag : Cell b → Option (Fin v)) (i : Fin v) :
    (fiber (copies e tag none) i).card = k^2*(fiber tag i).card := by
  let f := fun c => if copies e tag none c = some i then 1 else 0
  let g := fun c => if tag c = some i then 1 else 0
  have h := const_tile_sum e f g 0 (by intro p; simp [f,g])
    (by intro c hc; simp [f,copies_off _ _ _ _ hc])
  simpa [f,g,fiber] using h

lemma expanded_cost (e : (Cell k × Cell b) ↪ Cell n) (hk : k^2 = 2*j+1)
    {u f : ℕ} (hu : u + f = b^2) (K : ℕ) :
    2*(K + extra n b k j f) + k^2*u + 2*b^2 = 2*n^2 + 2*K + u := by
  rw [area_eq e, extra, hk, ← hu]
  ring

lemma expanded_level (e : (Cell k × Cell b) ↪ Cell n) (hk : k^2 = 2*j+1)
    (f K : ℕ) :
    (n:ℤ)^2 + ↑(seams n b k + k^2*f) - 2*((↑(K + extra n b k j f):ℤ)+1) =
      (b:ℤ)^2 + f - 2*((K:ℤ)+1) := by
  rw [← Nat.cast_pow, area_eq e, extra, hk]
  push_cast
  ring

lemma average_repeated {m f K : ℕ} (e : (Cell k × Cell b) ↪ Cell n)
    (r : Repeats e) (hk : k^2 = 2*j+1) (hm : 0 < m) (q : Fin m → Board b)
    (hq : ∀ t, LightsOutBridge.Quiet (q t))
    (hcol : ∑ c, columnBound q c ≤ m*K) (hK : 2*K = b^2+f) :
    worstCost n ≤ K + extra n b k j f := by
  let qq := fun t => copies e (q t) 0
  apply worstCost_le_of_columns hm qq (fun t => r.up _ (hq t))
  have on (p : Cell k × Cell b) : columnBound qq (e p) = columnBound q p.2 := by
    simp only [columnBound,qq,copies_on]
  have off (c : Cell n) (hc : c ∉ Set.range e) : columnBound qq c = m := by
    simp [columnBound,qq,copies_off _ _ _ _ hc,bitWeight]
  rw [const_tile_sum e _ _ m on off]
  calc
    _ ≤ seams n b k*m + k^2*(m*K) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hcol) _
    _ = _ := by rw [extra,hk,←hK]; ring

end LightsOutSize
end

/-! # Uniform upper bounds for all odd repeats

Only the parity of each base multiplicity is retained. The upper limit
in the certificate comes from character orthogonality. This removes
the upper limits based on the number of cells in the finite base grid. -/

noncomputable section
namespace LightsOutSize
open OMA.S_oeis_a353071
open LightsOutBridge.Walsh
open LightsOutBounds (Box Infeasible)

def wideBox (m h : ℤ) (pin : Bool) : ℤ × ℤ :=
  let u := h - (h - m) % 2
  (if pin then max 1 (-u) else -u, u)

lemma widen {m h u x : ℤ} {pin : Bool} (hp : u % 2 = m % 2)
    (hx : roundedLower u h pin ≤ x ∧ x ≤ roundedUpper u h) :
    (wideBox m h pin).1 ≤ x ∧ x ≤ (wideBox m h pin).2 := by
  have hm := min_le_right u h
  unfold roundedLower roundedUpper at hx
  unfold wideBox
  cases pin <;> simp only [Bool.false_eq_true, if_false, if_true, max_le_iff] at * <;> omega

lemma repeated_walsh {n b k j r t v g cost : ℕ}
    (e : (Cell k × Cell b) ↪ Cell n) (rq : Repeats e) (hk : k^2 = 2*j+1)
    (hr : 0 < r) (ht : 0 < t)
    (tag : Cell b → Option (Fin v)) (fixed : Finset (Cell b))
    (q : Fin r → Fin t → Board b) (hq : ∀ s u, LightsOutBridge.Quiet (q s u))
    (sig : Fin r → Fin v → ℤ) (h : ℤ)
    (hsize : (b:ℤ)^2 + fixed.card - 2*(cost+1:ℤ) ≤ h)
    (htable : ∀ s c, ∑ u, phase (q s u c) =
        (t:ℤ) * (selectedSign sig s (tag c) + if c ∈ fixed then 1 else 0))
    (hsign : ∀ s i, sig s i = 1 ∨ sig s i = -1)
    (hmean : ∀ i, ∑ s, sig s i = 0)
    (horth : ∀ i a, ∑ s, sig s i * sig s a = if i = a then r else 0)
    (pin : Fin g → Fin v) (G : Fin g → Board b) (hG : ∀ i, LightsOutBridge.Quiet (G i))
    (hpin : ∀ i a c, tag c = some (pin a) → G i c = if i = a then 1 else 0)
    (m : Fin v → ℤ) (hm : ∀ i, m i = (fiber tag i).card)
    (pinned : Fin v → Bool) (hmarked : ∀ a, pinned a = true → ∃ i, pin i = a)
    (hodd : ∀ i, pinned i = true → m i % 2 = 1)
    (bad : Infeasible sig h m (fun i => wideBox (m i) h (pinned i))) :
    worstCost n ≤ cost + extra n b k j fixed.card := by
  have par (i : Fin v) : (↑(k^2:ℕ) * m i : ℤ) % 2 = m i % 2 := by
    rw [hk]
    push_cast
    rw [add_mul,one_mul,mul_assoc]
    omega
  refine worstCost_le hr ht (copies e tag none) (fixedCopies e fixed)
    (fun s u => copies e (q s u) 0) (fun s u => rq.up _ (hq s u)) sig h ?_ ?_
    hsign hmean horth pin (fun i => copies e (G i) 0) (fun i => rq.up _ (hG i)) ?_
    (fun i => ↑(k^2:ℕ)*m i) ?_ pinned hmarked ?_ ?_
  · rw [fixedCopies_card, expanded_level e hk]
    exact hsize
  · intro s c
    by_cases hc : c ∈ Set.range e
    · obtain ⟨p,rfl⟩ := hc
      simp only [copies_on,fixedCopies_on]
      exact htable s p.2
    · simp [copies_off _ _ _ _ hc, fixedCopies_off e fixed c hc, phase, selectedSign]
  · intro i a c ha
    by_cases hc : c ∈ Set.range e
    · obtain ⟨p,rfl⟩ := hc
      rw [copies_on] at ha ⊢
      exact hpin i a _ ha
    · simp [copies_off _ _ _ _ hc] at ha
  · intro i
    rw [fiber_copies_card, Nat.cast_mul, hm]
  · intro i hi
    exact (par i).trans (hodd i hi)
  · intro x box px
    exact bad x (fun i => widen (par i) (box i)) (fun i => (px i).trans (par i))

lemma wide_certificate {r v : ℕ} {sig : Fin r → Fin v → ℤ} {h : ℤ} {m parity : Fin v → ℤ}
    {box : Box v} {pinned : Fin v → Bool}
    (he : ∀ i, box i = wideBox (m i) h (pinned i))
    (hp : ∀ i, m i % 2 = parity i % 2)
    (bad : Infeasible sig h parity box) :
    Infeasible sig h m (fun i => wideBox (m i) h (pinned i)) := by
  intro x hx px
  exact bad x (by intro i; rw [he i]; exact hx i) (fun i => (px i).trans (hp i))

end LightsOutSize
end

/-! # The data needed from a finite base board

The repeated upper bound also applies with multiplier one. Combining
it with the original lower bound recovers the base value without using
the original finite upper certificates. -/

noncomputable section
namespace LightsOutSize
open OMA.S_oeis_a353071 Polynomial

def FrozenCount (b f : ℕ) := ∃ s : Finset (Cell b), s.card = f ∧ frozen s

structure Family (b d f cost : ℕ) : Prop where
  pos : 0 < b
  degree : d ≤ degreeAt (b+1)
  sites : FrozenCount b f
  lower : cost ≤ worstCost b
  upper : ∀ {n k j : ℕ} (e : (Cell k × Cell b) ↪ Cell n), Repeats e → k^2 = 2*j+1 →
    worstCost n ≤ cost + extra n b k j f

variable {n b d f cost k u : ℕ}

lemma Family.base (F : Family b d f cost) : worstCost b = cost := by
  have size : b+1 = (b+1)*1 := (mul_one _).symm
  have r := repeats_of_size F.pos size (nullity_eq_degreeAt F.pos).le
  have h := F.upper (j:=0) _ r rfl
  exact le_antisymm (by simpa [extra, seams] using h) F.lower

lemma Family.extend (F : Family b d f cost) (hu : u + f = b^2) (odd : Odd k)
    (size : n+1 = (b+1)*k) (dim : nullity n = d) :
    2*worstCost n + k^2*u + 2*b^2 = 2*n^2 + 2*worstCost b + u := by
  obtain ⟨j,hj⟩ : Odd (k^2) := odd.pow
  have r := repeats_of_size F.pos size (dim.le.trans F.degree)
  obtain ⟨s,hcard,hs⟩ := F.sites
  have lo := lower_repeated _ r hj s hs
  rw [hcard] at lo
  have hi := F.upper _ r hj
  rw [← F.base] at hi
  rw [le_antisymm hi lo]
  exact expanded_cost (tile size) hj hu _

lemma degreeAt5 : 4 ≤ degreeAt 5 := by
  have h : F 5 ∣ D 5 := by
    apply dvd_common (dvd_refl _)
    rw [F_five,map_pow,Q2,map_add,map_one,T_shift]
  have hd := natDegree_le_of_dvd h (D_ne (by decide))
  rw [(F_degree 4).2] at hd
  exact hd

lemma degreeAt6 : 2 ≤ degreeAt 6 := by
  rw [degreeAt_double (by decide : 0 < 3), if_pos (by decide)]
  omega

lemma degreeAt10 : 8 ≤ degreeAt 10 := by
  rw [degreeAt_double (by decide : 0 < 5), if_neg (by decide)]
  have := degreeAt5
  omega

lemma degreeAt12 : 6 ≤ degreeAt 12 := by
  rw [degreeAt_double (by decide : 0 < 6), if_pos (by decide)]
  have := degreeAt6
  omega

lemma degreeAt30 : 10 ≤ degreeAt 30 := by
  rw [degreeAt_double (by decide : 0 < 15), if_pos (by decide)]
  have := degreeAt5.trans (degreeAt_mono (by decide : 0 < 15) (by decide))
  omega

lemma frozen_none (b : ℕ) : FrozenCount b 0 :=
  ⟨∅, rfl, by intro q h c hc; simp at hc⟩

lemma frozen_dual (p : Cell b → Cell b) (z : Cell b → Board b)
    (hz : ∀ c, (toggleMatrix b).mulVec (z c) = LightsOutBridge.target p c)
    (hcard : (Finset.univ.filter (fun c => p c = c)).card = f) : FrozenCount b f := by
  refine ⟨_, hcard, ?_⟩
  intro q hq c hc
  have h := LightsOutBridge.quiet_orthogonal hq (z c)
  rw [hz, LightsOutBridge.target, if_pos (Finset.mem_filter.mp hc).2, dotProduct_single, mul_one] at h
  exact h

lemma frozen_basis {a : ℕ} (masks : Fin a → ℕ) (code : Cell b → ℕ)
    (hB : ∀ q : Board b, LightsOutBridge.Quiet q ↔
      ∃ x, q = LightsOutBridge.combine (LightsOutBridge.generator masks) x)
    (hzero : ∀ c, code c = 0 → ∀ i, LightsOutBridge.generator masks i c = 0)
    (hcard : (Finset.univ.filter (fun c => code c = 0)).card = f) : FrozenCount b f := by
  refine ⟨_, hcard, ?_⟩
  intro q hq c hc
  obtain ⟨x,rfl⟩ := (hB q).mp hq
  simp [LightsOutBridge.combine,Finset.sum_apply,hzero c (Finset.mem_filter.mp hc).2]

open LightsOutBridge

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma family5 : Family 5 2 5 15 := by
  refine ⟨by decide, degreeAt6, frozen_dual Side5.p Side5.z Side5.dual_valid (by decide +kernel),
    Side5.worstCost_eq.ge, ?_⟩
  intro n k j e r hk
  exact average_repeated e r hk (by decide : 0 < 4) Side5.q Side5.q_quiet
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma family11 : Family 11 6 9 65 := by
  refine ⟨by decide, degreeAt12, frozen_dual Side11.p Side11.z Side11.dual_valid (by decide +kernel),
    Side11.worstCost_eq.ge, ?_⟩
  intro n k j e r hk
  exact average_repeated e r hk (by decide : 0 < 64) Side11.q Side11.q_quiet
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma frozen9 : FrozenCount 9 1 :=
  frozen_basis Kernel9.masks Walsh.Grid9.code Kernel9.complete
    (by decide +kernel) Walsh.Grid9.fixed_card

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma frozen29 : FrozenCount 29 53 :=
  frozen_basis Kernel29.masks Walsh.Grid29.code Kernel29.complete
    (by decide +kernel) Walsh.Grid29.fixed_card

end LightsOutSize
end

section

namespace LightsOutBounds.N29.Wide

def low : Array ℤ := #[1,1,1,1,1,-6,-6,-5,-5,1,-6,-5,-5,-6,-6,-5,-5,1,-6,-5,-5,-6,-5,-6,-5,-6,-6,-5,-6,-5,-5,1,-6,-6,-5,-5,-6,-5,-5,-6,-6,-6,-6,-5,-6,-5,-5,-5,-6,-5,-5,-5,-6,-6,-6]
def high : Array ℤ := #[5,5,5,5,5,6,6,5,5,5,6,5,5,6,6,5,5,5,6,5,5,6,5,6,5,6,6,5,6,5,5,5,6,6,5,5,6,5,5,6,6,6,6,5,6,5,5,5,6,5,5,5,6,6,6]
def bounds : Box 55 := fun j => (low[j.val]!, high[j.val]!)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_0 : Infeasible signs 6 parity (traceBox 2 0x13028e bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1110111010000110110071101001010110711001107110077777 0xcccbbb4bbbcbccccbbcbbccbbbcbccbcbcbbcbbbccbbcbb5ccbbbbb 0x58a2ad2493c822b1ca8460a10adc324f088ac121d6da00c8a9f
    #[
  0x1568094a01568094a01568094a015680949e1518,
  0x10088b40b88ed04c810e13b41320438440222d02e1e2518,
  0x1506700853a6c22c1b4c02c71bc04219088202909237290805806c821522c804228544bd70dc0582909020290802c4645a58ac84a0a01e9c9b269c415da1401510280de418ca20518c0952a,
  0x1003ac01c124f1a2488120c910c4c045c0c120811000e4a5e401c1e351b,
  0x1734001b3d0c7506019384a40907ac638060d810408c0852a00c1b0e102308811de20470d6c2801023318360210231ac63845ccf70408cc1023689144050b441b3d01836530d1d407506a8c1b04102310d1d6250b4456c280306c68f21dec1b2018361c204718d1d571526,
  0x10f4047860a1228c428c051d66b4056c404d60a0614540a0247810f4c51c051ca28c428e44ca20a12e65a666247864c840a2ee6401eba6b4056c404c05c100a020a1eb521,
  0x405a3f003140c6e640d8711cc81b0e210168fc00c50316251a,
  0x7e6006328031b400fbc160c,
  0x2f04a4ad0cc00608,
  0x654159e25b051e0708,
  0x6d01044048c40f80779224603e40148419c805000f48820696cc050862c033c04dc648f629a0778a050c2ec2bb400f7c19cc050c149e5d80a6842e8077802edc051c148a19caab9eb524,
  0xa08010440404d0005b032002882ad2881002694102442832d984066707902064a2fa0c164520
]
    (by decide +kernel) (by decide +kernel)

theorem part_1 : Infeasible signs 6 parity (traceBox 4 0x468b6930a8e bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101001010110711001107110077777 0xcccbbbcbb5cbccccbbcbbccbbbcb4cbcbcbbcbbbccbbcbb5ccbbbbb 0x4882c71c31728a4722171abb0c93c220b0490c021d
    #[
  0x29c0d0304803e01e0cbd09784b7103109e05b00ea024403818302251b5c27168e030608c8058206022521942ca20310877458e1f3ccc0910245c05890a8384b07cc772dde9527,
  0x15881618a0300e000e90cac065986b8802c9158823c802014a88203021500138e370660845200420e370e320447901a8e1a8ebe0ebe0ca100b30e47ae4e81380086040a86d5003c8ebf8cc3940a949ddea628,
  0xa01c900ca34b04760065287410e9a5c8687007402f801910874075077833705b809c830a4c1d292c099e301c22e5f4e030a0ce466789303053153831b85b3c8ca14e74148c211162136f2a528,
  0x1008a128884000f81808c0c04081a224a818006048ca320801a1a5e261b,
  0x8020d26000a04a40808,
  0x29290269e09a60a49f13ee3e0610,
  0x27020141248807980a0834b4d4043809228ac20104950881002a512c60d1430001420c027c840f38ccb2e204098973b6403b8095343b80f801f00021851486030c160d24150a55028bca527,
  0x888290221802031e9c0019013c811a22029e16908c06562618,
  0x77802404398439823d80030a0e044c00328453022011380077823d947402b5002b284104399839a0242cf680530e410cb9223610362c39841c942440241ca61f,
  0x27802fc73900e6156c1930209150c009839a447302bf08722c0c42f80bf00e411c801c880910be20e453488a2007272d80261d80004a3be4669a2f954e44894d1cde9623
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_2 : Infeasible signs 6 parity (traceBox 4 0x46ab6930a8e bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101601010110711001107110077777 0xcccbbbcbb5cbccccbbcbbccbbbcbccbcbcbbcbbbccbbcbb5ccbbbbb 0xe9c3668b9554b2522ccd826d5c82d621d54a132ad48a9d99a974480f2a13893d999a3058a2b766aa84921d576ac480e58e30508562d2432bb088755b8200aed4fae7
    #[
  0x501a2a120028883c84a62128280123900e2a80a10a2208ae6050146d9e800904a9026326c461d,
  0x80029008e00061049a4f00438002e2011c804528181fa3614,
  0x10f1ce7c39f0f1ce7c39e0510,
  0x1808f40132840ca103100812620120dd40b361e0f07981bc3615,
  0x480901402052001142084d202b36a384208940284809098a102c4c900b30c662409063844b8006bc561d,
  0x6500868008010580108a5c8e081aa8826daa65040808b1005c8643003202540ea000080c2192430c21ad0e102980108a5c864318080832227e50108410b6a61f,
  0x69020c401100300c04c02a0078eb1b10e304908b0069ea0c34f68408a30c6a07807be300a027807924205905aa661e,
  0x1248008243000a3c04f20543cfa020b866c1614,
  0x2600e60b9a13980c006a039cc12fc0b6009960e42264ae695597a660b1d05f94e6045a23e4a86105f1133d94c87ca05f0ddb1267ef01a4078bea2676a520,
  0x800400029022191e13109a8600160a13300a900a1e808e005a8e261a,
  0x1b0000d033490f190305d013878f5e1612,
  0xc07c00109281c0130920e269040d00501158e85052090a1609344b23619,
  0x810480828488020019021b9e009e6180191f01803a801c5e2618,
  0x1008400220e828e0b1e80fc80018400128e10900a1e80fc2617,
  0x19202dc0ea00b7006c10d81248b3702f071481490a2424da1a6d15212890c7e4c00049265b2a6e0e4c21f86b7196e306c3120a80107e4990708905b3836186e3088e9623,
  0x2020288002b8000c016118402980e0586e101c010980001c239806f2026318cc80002681e4007c461f,
  0x10040119e538ee88010030ce086738672d001006803142315029c13c8000e0de5617,
  0x8d84b410d82740708,
  0x40402110460000042042201880424e228422790a000ec97ade100c0b104c81846662d04680e579e20282e5522,
  0x471d210a140423d628166508628c034a28208f5043eb6283eb6108f54296111008f58008f4931469c0d7038aeb4198a34b207a1e21988008f502851022198c608f518551c82ccbc80d701a11ea9c93d318bc24706b80206b784ed6b8903d0505996f2522,
  0x430156003805200642ed0864a0e114825263c82a21ab048331c7e0e2948aef1948880544df0c0d3040e0098504215e325035503d6a0201e350962df90069523,
  0x1000ea80403842208a608842100e00280000800288a210900189e280004e8810409a03a028080024082a58464623,
  0x8c02846400080a0202620e44644616de4000fa01081a56825a6048125e351d,
  0x110c81c664f81bd10ca532160c,
  0x98814904d4017810b9b3f004612ac10b840b884201c009f9a2d20753b5204e8a059da9494a54df46a1042024ee519e2d00424322d088e8f9237194a6e0a2c0851b19ef305c6a525,
  0x1fe08840c0e1697a008840c0e1184d7de2610,
  0x65b28820520d0c124b24010920b2d11103820180c08050407802428558898361b,
  0x102160a039058629079041acf20001940223821881967a443a3616,
  0x7281dd0448339400d8c64045a18b461f801b00360529172921118361494412065238927990b7b87b8003605bc2a51525046c1044a16808080a4104421b0e64445a2845369069625,
  0x137ce203a41621118c621b5021b016c0b1491854d098821412a42f02b50406498840d78c5e1b001804d6851e3805fd02a098821b08e06315b18338086c0f85634e1b488fa9527
]
    (by decide +kernel) (by decide +kernel)

theorem part_3 : Infeasible signs 6 parity (traceBox 3 0xb6d30a8e bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116117010000110110071101001010110711001107110077777 0xcccbbbcbbbcbccccbbcbbccbbbcbccbcbcbbcbbbccbbcbb5ccbbbbb 0x324ca7d82e58b1552bb5093d329f6c29135ab74480f1c34b5da09853eaddac9628b14929f203948ab7182842b1666195b8449e0802e343aaf55daa1
    #[
  0x1c05051072940110401208ae408e36b50600ca71138a3890d316e7091aa800003b6c4709e551d,
  0x130136105290981130c3f80129c25004a532ce12846529300064065981900b0632c20600656460419561f943f427c0363a9200cb707ef0fce12850b304be52dea522,
  0x88304958288c0101ece0d1e82ce101abc2611,
  0x8c9a7810e212074e042b0fffa08d6e3c4cd1e2515,
  0x1760add005d82904007c08e908460003c38e8094708268a17440ba008c007c820b8417600ca551100710f03c086c0c3e02174c0d8280f203e16af842ec086c1cda1eaf8151ef14748bb56b623,
  0x10010121380a108282382c020221122048880308e2008c200a42e488658822198f20be22d89e461e,
  0x1300ac013006a0708,
  0x414c0c0040425802411c1a4e0cc8021838c882103d200486323a351b,
  0x50c40e234da19b201085082c0d48eaf4479260125b0a50c410eaf4a19b220581820eae2b0a4c8cd97101d5c81d5e150c482125a00cd95b0c0001606dc0b037cb42cc496c30757881606181d5cea5340866c84b78f283ab88c63fc83ab8a24b51875796631f0ef0e7b1526,
  0x2200de4233880c00e8233c020028108e8510010600a84c180830619843313c204e05a28040386705e441982a89db8c3080a28a8e0c665bd81613a961f,
  0x1dde22da2a00f950698e04cfc649171014c683158c6298cabaff07247066f548531a048b878531bac270ca6380870d199f8b0cfc4a3e5470a6338531a1f2a88cfc61da2a599f8b3e554137aad3e54933f1814c708298ca870d599f8861c37b0524,
  0xb00030000908aa8040a0850c3213a588ca2212a80f125904ba3617,
  0xd00c400d00b20708,
  0x8102c1880a820a8060842a80558b8e050d04cc0d990199062a822a862a976e0e96881504a104150cac0420549681588e6094e204ec95c42a2a980aa4764ea61f,
  0x40063b0800a0220000e1382446a60498064908bc000e4a04a4c006108c01b8e47c6e461b,
  0x130a13021ea01b0216031a9e170c,
  0x8680da08680ba0708,
  0xbc13bebbd3ac0608,
  0x2a0580d00140a115860270086080182604600c118eb010002e300218e00c579e7004038d18e108222c01fc561f,
  0x7c07c07c07a0608,
  0x12c0520220181c506b204b1c69a5c42000d25f04f810c50210156dc0601866410218204537098001831a10d10b8018358030446ce7620,
  0x16829a01682980708,
  0x300868045a04840124134a0402160312041560003800e9349e8420044ce361a,
  0x316033c053016100a4114883e0614087ac19c29b883d082823e403e06ba026e48a4a149c29159e1a98b7c80cf20a448a4d291af9526e0584114ee961f,
  0x11bcdbf1c0dba0608,
  0x26e135c19c0138251e38bc877805f185e017c52f822f00be62fc04780ef34be017c817cb37005e09dc19c0168645e0bbc7178aef0c5e58bc08ffc961f
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_4 : Infeasible signs 6 parity (traceBox 3 0x9213028f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1110111010000110110071101001010110711001107170077777 0xcccbbb4bbbcbccccbb4bbccbbbcbccbcbcbbcbbbccbbcbbbccbbbbb 0x0
    #[
  0x101010100000000310101010000340000003c005c008000541718
]
    (by decide +kernel) (by decide +kernel)

theorem part_5 : Infeasible signs 6 parity (traceBox 4 0x4849253028f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1110111010000116110071101001010110711001107170077777 0xcccbbb4bbbcbccccbbcbb4cbbbcbccbcbcbbcbbbccbbcbbbccbbbbb 0x802b1
    #[
  0x10082446031980c42490c8680030020c47402048840272003cc064101885a27135fe361e,
  0x801c800d010d009e0c809288808c002d0130009c009c009c1afe261a
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_6 : Infeasible signs 6 parity (traceBox 5 0x2404869253028f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1110111010000116116071101001010110711001107170077777 0xcccbbb4bbbcbccccbbcbbc4bbbcbccbcbcbbcbbbccbbcbbbccbbbbb 0x0
    #[
  0x1030613030613030217030216020a0e020a121e200a120acc1718
]
    (by decide +kernel) (by decide +kernel)

theorem part_7 : Infeasible signs 6 parity (traceBox 6 0x15e2414869253028f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1110111010000116116671101001010110711001107170077777 0xcccbbb4bbbcbccccbbcbbccb5bcbccbcbcbbcbbbccbbcbbbccbbbbb 0x3464a8582e58b2d4faa50a855da1d4c6f5222576811a9e386956b4f30b14b2cb53e5092a12039508c14aed62adb1087553b6d0c1012c55420127a25
    #[
  0x19801218660048cfe8f8efbe0610,
  0x1f81c21fc1e00608,
  0xc183160c9832c0c583400d583860710,
  0x301024080148864b639008041601288280a189886407210c968360049d482001009e361e,
  0x8e35278c3ca3e04ca3022922b575b87c48a1518,
  0x302066020802000619801084e808c851092028580491045816a280e278e4ae41e778be551c,
  0x40714a40019c0004d6001c8006d8585e4446d1ef6e5e5e46f63519,
  0x12cd54225c02502f02a9009424b47183540896c5e012cc4b25500e26849708a049c4b025c65e1a5c2717c2018de12dc12012df8d025fc951f,
  0x9c042c8021421622160442c842c22c90b24a42c4379c9c002c8416181606379ebd8059102c9a2c8242c0f55c2c940b0a42c859080b250b804dca163816165900379cb521,
  0x952011b00c0e434486446e168164028083d05440119a51aa160560480e47c003c451d,
  0x130942538ca541484544a711965004000486240ce47b405400a44801918400a044311060011204847800443781697ade5526,
  0x2d00df822d800d9418401d0e058a2e02c00e3904250a27e01ec00d8694001bc8160c058228820a06004d1c4a0c4c05a2a4802d80058619b20200d9c433424db6bd400d961bc62994ff140f68b526,
  0x79035049709e502d092c688412c34e00f0c1d425e111292e05a18b4b3f735140e28746f30039a2d0968e5a17d888848f1a7903cdcd418f17f6512e89522,
  0x1108c4600439940307110d04221138199205820e58830151384a27103793e451b,
  0xc665880530cf1184631166138d61400022c886ca862105c55204108b0c19d4019569007c551d,
  0x4aa004f9a7434f92551b844114cd5ebc5251c2515,
  0x2000bc01e003c0708,
  0x45c10727db846d9c1027da01b67003bc99a63a5004fb613bc9c231d28e13ed00b35c6827d8127db8584a124b35c10ef24909f68ebd54004fb6484fb4531d28831d22a2e08107790131d28a3bc90c63a4804fb4363a5804fb73c27da3e3a62018e90463a5187792218e94404fb151626,
  0x1ec08e250c8125c24b907d428e081408a94973146038800c0d156bd643f12453c7d028e384485e18577fc8442329080971a1002c1e25944b0cba44b8a3894579506b15dea524,
  0x7bf7be7bf79e0608,
  0x4854288440295a142807980842008028444900e01a82091aed6065419f019364619,
  0x15a020602b52338a67119e1228c930022008809e42081149095a78885339c67099e233c12b1af2042102b4c5f1f490d7c1159822086714ce245402b1c9620,
  0x682382f448c490a61a0422891147406c0fda4023843027c200a30c4c25152d2244412b8a3045aa258b0202000c2425027e0dd58fe7523,
  0x16c810203f1db1c3870fbe160c,
  0x1bc3870a0449105207c2bc048811e2c78b1e1614,
  0x562a54a5a53e0608,
  0xb23235262b1c0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_8 : Infeasible signs 6 parity (traceBox 6 0x15ea414869253028f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1110111010000116116677101001010110711001107170077777 0xcccbbb4bbbcbccccbbcbbccbbbcbccbcbcbbcbbbccbbcbbbccbbbbb 0x3464c3582e682aed62a576a153a638e9112bb4078e29f666add979a44aa84c1662a5093155b64072db52e30508436a84304542aed4c824a20172a91
    #[
  0x4b02a40970d056cf017804b684809708941415a5e52e025c297812d02514bbf2e0094225e4200710af3484150565e0049c3801c45415af1e9520,
  0xfccfb6fc0fb60608,
  0x2054400300c609a0005c05d000004401634095ccf1ae89940a10bf0122530038fe451d,
  0x40040401a188486912800400e10bb0ee69169048074151944c8106bfcfe451a,
  0x1884f0071b00422a1088841a1141a15c205008846322a01dcca427a19085705401c6af51a3c964522,
  0x5904d3100c3a3807f827418382dec064064c0146587080a8ef012f63aac1348a1c2a40a8549698918010c103872b9803003205300074c39001c194c03d8019081c5784f101e9625,
  0x504801046c1de1014051056500c0961ce1d0d86120041122149d87085a9007c7805c551b,
  0x48142088a84d69ec28819485e12284f5e5092885e424a9488c616c834351d,
  0x1ed091420c30e0015220920c20e04ae008822248e0f0e0b2081518e0082220827923e105f732357707808383afc4ef09b164529d4e1508e0a82400c5357a51608208b49526,
  0x1ec4fd02e421218c481203c00ea128166201d4e311378231187882a3268b7f9ae54a019b964965fc43121d4e6e090e17800906248078d417d9a8315959c9523,
  0x60800d8245001b8c148229031c0029185304bb06148e91820d823e120d8c14841b88290c291822020dc0a6046786220637303e06148606965a0ea61067827c86290a0694452060842916a625,
  0x217099e00f002c0c233996123da4880a10a2c001c20390580068305c02a0c5c80061160ee8045ca06840e0c50bcad017232fc21724ad186c1128e05809160f8803c4019da8795ab0c3ea527,
  0x4d04908b01260820dc8018002021082022c3222390d8160403a31324a00dc52633a04284081128000cba60429818180086a035a5810cf840cb4c85a0c0b67626,
  0x8e802010517406090200162891098414050c41004111c9e530183904806013dbe361d,
  0x767006720033b000ebe160c,
  0x17c91f812f16c0023c10f842f21be01bce0f9e5f08be264022f891f053e68fc627c12f21de02fc1979a0f013e90fd4b8123f2a3e00fc277b6961e,
  0x9202a809202680708,
  0x614149d0630a18820007808c3022a9064c05000393e3613,
  0x9e004112d804032a001050ae10888004c101a4594023abe3615,
  0x179f7ae7de7be0608,
  0x180b0048200c2359841016c2204412240240821594481860298ca378c0d00f61384431940118571785e5521,
  0x212044804010108a8845006d0c92063142018b2829007230911a109800931a221440042196104008c0134561f,
  0x2610314880b5804d011c2335c400f622be247311d16520ccc47084d30315b063aa26c60c10988cf0324ca2084da0c099c6888a6ce1920644bc151482600184885e67e9526,
  0x2800021938140f21a2c84c0211a9a0df2e30c160f2202c1c3615,
  0x17a379d79b79e0608,
  0x75c02052210904842093402002f9100087008310001b23249b004f14c96361a,
  0x1481554568051e0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_9 : Infeasible signs 6 parity (traceBox 6 0x1152a0560c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101001010110711001107170077777 0xcccbbbcbbbcbccccbbcbbccbbbcbcc5cb4bbcb5bccbbcbbb6cbbbbb 0x80c114fb33040162ae7
    #[
  0x3082c04042018021b92c0882209a6828000488c20900c602a4910061a80070cf44a0234882461f,
  0x104e10500a110032340b41cc191c23184e03148201840487a082081507036c406434a05876551e,
  0x82000500888016c8008a04001886ce860a12d00a602615,
  0xda5604049015c0900077405b8224054804002368e6d0d250c00980026d2d240090236b66d1c4812000a500800822037001206c90cda2893136da961f,
  0x10031020104000c1697003406000c130201541712
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_10 : Infeasible signs 6 parity (traceBox 7 0xaa115aa0560c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101001016110711001107170077777 0xcccbbbcbbbcbccccbbcbbccbbbcbcc5cbc5bcb5bccbbcbbb6cbbbbb 0x1c3460b269692510e9220d0c72cd1887452555c621298608096dadf436ccc0243
    #[
  0x5c002c001c013c0808,
  0x47024902788061004284878611040e841b8a0c8a22000604358219aeaa80aa942d0a0a9a3c1e1312288ab302490af6011682b3002d0a33da4088200a0408311a0cc2a621,
  0x209020201e60201090002e8170c,
  0x20109000208020c02d709e6170c,
  0x826008880310c0308c0310400082488a63d01048a8c0012ab989a0490268be679de461b,
  0xfacfcefb0fbc0608,
  0x29c0fb00ec7d403ece9b0a9dee3226d22f294cefb02cca5f49adc0b11ac023308c853082cecb294c4cb008c7c8041d85f485c55ce26e05f90ef69521,
  0x5034401803804820203804208129902e8f57a28e8c29000e012801824ce17000f83e451e,
  0x66490f40e14e28c07ac051c2144014520a0eae0056ce14401e9a38001e9c51de708056fc1e826640a3c8c2807580144e5c203d483830197c383eb51d,
  0x1008250043002c020e030008e1004f13244100010014030c0090c0310e0788e3719,
  0x182802240212c02083200410083c0e4007b081600210180d470411280e866d88b8361d,
  0x408020899000510e000f0006c8741211ae270f,
  0x804090038c21882248820020021a0a28980830ae20042a2600a40aa4b81e6783e461a,
  0x10240078018000903b007c160c,
  0x4908dc0061841806ab1f0d009280d00119821804309e490f56813e0c30822480b78ac3810d00f4803080309430b2309aab0e181ec3801802f4804904308024800c24180719813220495aa625
]
    (by decide +kernel) (by decide +kernel)

theorem part_11 : Infeasible signs 6 parity (traceBox 7 0xaa515aa0560c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101001016710711001107170077777 0xcccbbbcbbbcbccccbbcbbccbbbcbcc5cbcbbcb5bccbbcbbb6cbbbbb 0x284c915bb614481669e576b9ce2553460b145b6a5c92cb66a4070c148bd6d880cab422db5be0928b6100b2d5eb25
    #[
  0x5884c382088412001b0236863081010005843082520a058695802d80120280008c84059a3d06058a770c0c004006151236945884029a6a9a58865898059ccd06b4c60c06152e02821232a625,
  0x48416f1a8501360ac8042822c272201600160a2c5d36316002c106f01bc0162d5902c800585e4419082852dbc10b00b2005831bc81bc516042c142a70b0a16269622,
  0x40028068b41a00144f4202a1e83400289e270f,
  0x8e0046608c9148c5830462160a8e811d711c5044a8e8435294030d4c119446511c1280a232c23411c623843510e71ac8b8e8023008e0846b281211b423186bf1f26a523,
  0x140ea00c208e704209cb607501b0c4318cc386810dd01504e02430843182094508ba0da59d649460ce085901a5620,
  0x34c68663704ac5e2461202b3625109464c4c308c92931129293145f413063904cca4c43716bf10940390325cac99306992cf20b60095af92930e9521,
  0x80502e01970028006c02a0a1667b0c45080a10d2a1c000530200998811804d20d050da461c,
  0x4202a1e8340028a6800500d1683400289e270f,
  0x290414881480678d4d007c9d4d0253001480a6163e12148b0e80a622531923010ea03e0a148e2906bb00bb0453043e08f9802904f9978b812304e48091c467927ca03e1c291aa623,
  0xa410300dd0200003421f027c0316048c030028a0452181852904f9034003585031c6004ce2089095064425ba3375a0682303246730438736221cce1c8c30dde9622,
  0x11b89fe20707718554aea908e21950071291b491b1318a468071607062a715490e210707ff80aa283830700dc01712438518c50e0c54908d298d51c6ea520,
  0x3824280f202122000c00580e4814228140010a2005ae109821396e1a0005212430142291a83230461f,
  0x88802000020408b13012cd4c15600400003486a304b343e3615,
  0xd00c400d00bc0708,
  0x405854296015402a00a8c552508558125a815225806b3b0449601ac9170b057981055040595546b02ac702120064002aca4088a9a801855b17c2584c141ae49524,
  0x8088848a80800480118581b6809c0766850700829bce07662618,
  0xbc16618052184331c6108ce1594ad020c05980710861d9403319c00092828ce1f806902083687e5520,
  0xf02208c0180a8188028053040080900202480a01202908e02029c0405280582600d45402e00c0184e0208110270c200210801001c0386180319402e908010510021440081d10261820005140280080008700e0520bc0200452100134500a1c2098b40094f1623,
  0xc050183130ec887810886030e00041e1d8a2cbf9e5e2616,
  0x10481808092d9000580888a8ec2013886b700249cb82616,
  0x3c00e003d021005102840cc00100641612
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_12 : Infeasible signs 6 parity (traceBox 5 0x2a1560c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101001010110771001107170077777 0xcccbbbcbbbcbccccbbcbbccbbbcbcc5cbcbbcbbbccbbcbbb6cbbbbb 0x58a33324407341189a4525510b14322f08ab4123900b2d4fabb
    #[
  0x1a8066c09500910876410406a0ab9049e3a6033186341c900068038023b0426190459f016608341424a0d0a3414830a2c0920159045cda6033e8a0c54ee1c5900d549623,
  0x67017415505700708,
  0x1f41f81f41f60608,
  0x189f69f89f69a0608,
  0x10201832540c3600030000a80a83184ece0389d800201230563616,
  0x3e0828d110829641081ad2064342281611,
  0x1803004020001001a149e24080268866410060918e11db8013a611882688622b8061204c00ee461e,
  0x1406c1005019e70144901194f284520e1ae211029c2903400188030023180234a60840908a062a007064852087e06e6522,
  0x1b04c180009a11162042180130e0943291201211825f1402c04810004004c94709291c2298008402c638415ca5620,
  0x1781781781780608,
  0x8002f008002f00708,
  0x8498a28a848800801b81021c80d8ce8488021a8002782616
]
    (by decide +kernel) (by decide +kernel)

theorem part_13 : Infeasible signs 6 parity (traceBox 5 0x1cc562c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101007010110711001107170077777 0xcccbbbcbbbcbcccc3bcbbccbbbcbccbcbcbbcbbbccbbcbbb6cbbbbb 0x0
    #[
  0x240060a003111e006005c446919a0710
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_14 : Infeasible signs 6 parity (traceBox 8 0x530ca96b1cd562c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000510110071101007010110711001107170077777 0xcccbbbcbbbc5ccccbbcbbccbbbcbccbcb6bbcbbbcc5bcbbb6cbbbbb 0x2444a5d02e73c94ce1a30b34b2e7666512caad248bc80e18a5d508a10b9432cb08adc122f00b755dadb
    #[
  0x7a4300b446d14e164173c160c,
  0x1e10661885044020310219ed40836d609c408a07ca4184297134d93d024ec1d238df10d000a0a00006308680e09ae10f26523,
  0x26e03e411f069b095609f041f0138013664dc25d901e001e10f812e9abb0a700078007965d405c287872e9eda00f800f4407881e15f26e182abb8da0974203e607a09623,
  0x5e0018831c181602e46058a4314dc0b4402e040b0a1e0ae4881826e1134682c1530062144801a08370a7b1d343c54fea966e220652b0281846e6416182c3316e9622,
  0x5fc01988d305860988076008214d6051040f8204248a5c6482c8c4709aa303412388eab8ce0234546880a162028b877e05104232611426084c3004a3928b22c69622,
  0x2118c0008c440890411e250040918e0298e8798c001060188e03880009ac829fe461a,
  0x234016c1c8860b081e0af863b004324b60dd4133941311642b3883382e611cc415ce19901f1866407c6c88c7204fc158471d965b09bc381c3590496541e1a48f49469623,
  0x7c84af8c1c0e0b0e9e8ad78013840282388a66181084a488218c498e24880288164b380c9e821c0427867c82549a2180028424825488108c6ba41604600e4c0813d4a621,
  0xd084e80003aa228a9f8e7e8e0582630203962e804d8253884d8e1e8e2c8209cb38044f866702400480864f9e32800382340e4f8c7c820582131228880984518609e6a621,
  0x3e188c9e3f268e0e96964084269636260f,
  0x88541e0e48088a5696121a9e104c1282464e402002272e06b63519,
  0x20100000740018af402ba000e000819a270e,
  0xda05100ef02b8264096447203d88620b682ae020ae2b20bcaac015063b216cabc180484072b86d861a5ce30590240249061b2925680095e24071c0464d903e9524,
  0x2050645082a028c20084e488081a086ac060529101c36e038ca188aa4886300fc461a,
  0x86015102ca002106eb1043011e034016ca043200860053055104a804a8046400860064064390eb00860a6414fc02971664002102970151005304eb6e971e,
  0x6000440036053a12e0aec803632e41b6c31b1288185e181820300740cda283442f96588e9211d0477802f09486a58585a2961dc4338810d022109105a0450d4a9622,
  0x4108009082022433e295004999838e18e0c20a0450e63104100046020600049045272972023820442619394f9c1830213e3c48e2c42228212a1e7624,
  0x43c107108600b42946012d42284d7285c112d21fa89d2946114441f804bb016415d48b8c9159dcb58de058da451c6635dc54046268a2241860e0c2e5038e0152a522,
  0x1bd00502928376042d0e1e114011690fe0cce3b28c3c960504b800a0702a1324a645bc875906502d143edcab30c9539c2194021c8e44013630e41254a9620
]
    (by decide +kernel) (by decide +kernel)

theorem part_15 : Infeasible signs 6 parity (traceBox 8 0x532ca96b1cd562c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000510110071101007010110711007107170077777 0xcccbbbcbbbc5ccccbbcbbccbbbcbccbcb6bbcbbbccbbcbbb6cbbbbb 0x284c918aa24d6ccd01e56e874e2cb3460b146924971adf6c241738e4da3052b74aa2032e708a5c12c50090d63a9f
    #[
  0x4022085000192e80472010c804b0000c00072c59a2712,
  0x1ca024c0a4046228402080407853718e49104439000f3840103c6e638c402f2c03c25a5820181ef03c68b80c448a230c006abe605841703d6b4bc837840920caa522,
  0x2801a80801604091e1622221e0f003c042c929e02522617,
  0x20432522200286021000c218640c228401a0c00a49c0714030618d3a010084588123e01c86a44164561d,
  0x40018a50c2204150090c0014f006a150284308a410401c009c17c0180338054106c19086304218cb4de561e,
  0x138058049f3821177047d058a20a214ed634049448890010210a20e480342118484584a701042084847e834690610e48b49b24420092e7524,
  0x15c49cedb91ae0608,
  0x1540e4e08a340003c5a4461069863a81c488658400608ca4610a6560a778010c5880820c4a5b4a3dda708006eca28801c0804f67522,
  0xc0602001c80063648c422510280c9324011c8010154ee3614,
  0x1080401a2c8840051100002054041b0504a3c12458100008030123d0c0a2882c5e361d,
  0xf00a0840604408a00c610212d2388318a01d61982100700429051043344c88c100d2626847312b34c190f0d65620,
  0x850c08c80b08b206d25000c6541c00a10840c0c624404208460b5a4700060a66383522,
  0xf2014b20a803704b680540064008471908ed1cca19fc54c0a1950ec413094806432c3248c853f866e103219d883b12cb08dc71fcdf200dc093050640a5de9621,
  0xa601e803408644191844c9d00d181114cc907384422268440b813488452b480227f680a67915d4e04cfd5f025527aa25464e113808c0089e114ccc8454a31a9524,
  0x4715c0a1fb0a260860f251b21c025192247f582b1215b5504220a008edb861acd19703c61f7609ee19a898221544444f3d123d5825ae5120eb86347009130121acd3861e0e1acd7dbc54426743899d0c3c986a6748a1e4c18095025c0f98872c710b0f861e371525,
  0x10f1ce7c39f0f1ce7c39e0510,
  0x384a0081b79e384a0081b79e0610,
  0x13100c20060808a92220a290475803710370637180d8060ac300c8a805300301a370629060dae608053046e840d801b8022021b821b840d829f021b966ebe5318221006d2a622,
  0x3404090c1004a304003008a129c2148d61384613048018261bc402091ca0816589623580629070551f,
  0x400429842040a005806650224c960c10016d8080906a00844321b08c8a03904460de461b,
  0xc02060130200c0a4021400a02404000300a8049a8010241a150380b81108c021080856371c
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_16 : Infeasible signs 6 parity (traceBox 7 0xcad6b1cd562c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000510110071101007018110711001107170077777 0xcccbbbcbbbc5ccccbbcbbccbbbcbccbcbcbbcbbbccbbcbbb6cbbbbb 0xc14a7c40653e11738254ea84021d
    #[
  0x21188d52144022080b1c3020c1050a47301235e0d3a25c35d9d0a251e,
  0x18000001b40808,
  0x1910048900a802a351a240a45258000a3a1798d4e6621094960d2cd0010c5098240a451f,
  0xca1206485f1c094010939e6ed24a8f46369e6570063516,
  0x102838224000860e794060268f2f260cf9a2c08b661618,
  0x800114848a0a8000860792828610364486869e8a9e071a8c88065e261b,
  0x1781781781780608
]
    (by decide +kernel) (by decide +kernel)

theorem part_17 : Infeasible signs 6 parity (traceBox 6 0x16b9cd562c3130a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111070000510110071101007010110711001107170077777 0xcccbbbcbbbcbccccbbcbbccbbbcbccbcbcbbcbbbccbbcbbb6cbbbbb 0x3464c15ea9f5c875635954a150a648a8571a246a8128ab73c8bce1a30b7cb2535ba509106dad3c72db18944522f10adc319157a1134ae70401b5a6d
    #[
  0x5d7879e5d7871e0708,
  0x10600548041da824078408200865a761049000239061ba4542606624a351c,
  0xa10008440a11183ece039186089220049ac2223249a42023245a3617,
  0x3a882000e1e08223ec00e19e0610,
  0x1c007a009d40451368410e696d9c8ec00f13fc0f0c6e08080f13808c837040191e451d,
  0x1882c702b0422451026d822a209de2a01089c026f898ad4c0c220282a284623004451d,
  0x48cc030e61084a090f2339406c802008480a1020184358852058ce22882110e21c0e82a2c81266461f,
  0x11096030391806062710998c235f18060420909bc0307104ec3616,
  0x2dc217985e8647003410a041a9d3718d8d034243943528d8014400d0545116080680a2c4e6e34800d4243b00d7ac11470206fc9458a2f32dea51e,
  0x7a88d90c02d11ce02c82c160c,
  0x78421042a7de52878234c79e0610,
  0x100210443304230900410c2201cd118ca23ada6019cc78440e35e200808084a1311411a6e5890a5392e5521,
  0x4c041988c1a2b108808e06400b8bf00278808a08048108e0b088247e4519,
  0xa0800e1980e3a8220219a0282e11942059ac7980575840019b0099670003a601e23bae461c,
  0x1406080480e40120c5a4458c0607ac01228628a2e5e7e3516,
  0x17c8c15e2c791822f18b5e160c,
  0x58d6488200116e089e61a92611922280000a92619bc0060e22e9a61380a58a480276461b,
  0x14087001002d10a0300263310100335ba815c2f70284ca3651090f660129ec70451c,
  0x200080001680020408181e2e320a041c9b5e5e2613,
  0x85816400de0c2cd379e153d3600b042c0458124217a84160f213c841ac8b0a8085390a00b0285856431645c2c7160e58050a6c2c45974961d,
  0x20142384708231c0d80d0262146b00704e13c409823d039011a23b626e851a283c839161b0561b,
  0x110144310c24004e100de56102769443219e1884a5011c301023715ad395e03984561f01780c551e,
  0x138064280210416042c086418160416022c0864152d1a42802c001612162e16362c0016004280909cb2067a82160f38002104b21816040aa016142c461616a61f,
  0x1e013288084250888ce3193a94c2a683da84c87ba4294c5151105107115085c44e022249a4520,
  0x258e00d69ce609432aecc2dbfe00c12822aec11ad40f271c82437c0258e022e05cbbcc2b5a800a0f890abb06f1745406348609449ad40a7b68786b4c2055d28abb0e8624382ae92abb308abb187b6811576542aec01d82e41ad323db4af1522,
  0x12d38554c1095402a0b5cf1703b20d73a00f02095448000541423201f175560aab490091751ae8550154a2a085508028550c110a96407b5c44021aee9522,
  0x3856c4a2c223856d345846b856c089b7112c78419091190a08190920642667d3200c851e0c843864252190923214540c84241bac4e15be321440c851015e8c219096a58f4a7d3218642464b1e18c851e32142a8b09afa66783210f1521
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_18 : Infeasible signs 6 parity (traceBox 4 0x5bcc3530a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116111010000110110071101001010110711001107178077777 0xcccbbbc5bbcbccccbbcbbccbbbcbccbcbcbbcbbbccbbcbbbccbbbbb 0xc172c54aed99aa1509253244a689719043a80f2e338b35639a4b260b145ba4972b39208756d8e18aed178a10a8432bb56e1012e34860105a9f
    #[
  0x7587607687540608,
  0x35832c80552014003809284150cc840a8105041505ec180c4220c89003218282a300550620000c42700be17a200907778ccf0806480c2679f10097434a85d8803044323956537dc9626,
  0x22805c007301fc005822e0273145a056832208b81a2a10b405086441c881858473062d0d9e03986220c730286328480b0c16202c30589ad10a11088033c61694441d9ec170f2e569626,
  0xe82ba00e82b80708,
  0x9086968200049cb400608099809c820058005c2613,
  0x9002b009002a80708,
  0x9c06140c989c00162a08080e131008008c0e048610861e762618,
  0x3186bc0065066d878419019b71e21c6b81516,
  0x3888c223888c9e0708,
  0x5d8406100c83bc42484a31070e3b50198c38106692082ce004d58fe0699d01c47d2866758c21c0063100840e0881104910d8a2d98020182885e0108448040430af70ceea524,
  0x4900850615108c0076042c00b9040e0f73046f041500a3040e0ef5028c04e612e60129026004a311291ee602423b820294010b08510460097a00490c1d12602e0e8a9721,
  0x3480d223490d9c0708,
  0x6e06e46e06de0608,
  0x57c00802223424200805c5280610,
  0x3000e180010002800110119010d01123a02080f019c3e1717,
  0x20b0a0408c648000400a0080643904e40066180893084c328b6410ca0880260020f1dc461c,
  0x6109246248255881800604924036846d243030c086e01b8006061e80b100e814934f448dc084903a23680949101810c2021801e1c3004600090212709620,
  0x601c8599900c8e2e85880f9eb02e1c3e2610,
  0x314c80b194c0180388c5e160c,
  0x2ad844ab61300cecb2306106779819de80815504a5f3252f816d660102ace2a09230810159ff7019dd42a0928cef211617288e444c87c20e8d019434331500e40ab0902ada40ab08c201c7ae011366c44d9b4190f4e26cd5040ab91521,
  0x3000000018090020200880a80504800c100300e200811002000040b580700e02c21810002108780005c201801a508e4722,
  0x8280ea08280da0708,
  0x30426081070a78415c02b808c07d8123094600f50e5470d0a110422108a11e852ba4346f4c08d00ed0c341728015ce1a02f50c69488961a30961e,
  0x600a0006009c0708,
  0x1781781781780608
]
    (by decide +kernel) (by decide +kernel)

theorem part_19 : Infeasible signs 6 parity (traceBox 4 0x5bec3530a8f bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x1116711010000110110071101001010110711001107178077777 0xcccbbbcbbbcbccccbbcbbccbbbcbccbcbcbbcbbbccbbcbbbccbbbbb 0x101c31548a10d255d864aa1121824a6ccc021d
    #[
  0x1c2219221c22181e0808,
  0x600d000600dc0708,
  0x2010100820000cc0630000c402b0002c00180000c000b0000c40320005c361a,
  0x1011901ea1a221a181a221a1e170c,
  0x2d5022001384073c105000280078c241621e3016a806ecd04f182730500409dc0a080c9203c0609c119210500142006ec10f018270c280c09d80a010f118138a46400a0702740139cb622,
  0xc008200402581804008230482184070203f8826031c050842181845a0240398a408c4093a461e,
  0x282806084008d202000008a431024001c0e8de21080409012210621a904411c0908e200dc461d,
  0xd1005a809600f50c52805e86138100807a02468a5680428813801f021f1e173a07de1b042f0072048e0427065e8037001b0692005ea01f1c07980780078807840f8a0fdca622,
  0x1801200018005c0808
]
    (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infeasible : Infeasible signs 6 parity bounds :=
  (split_infeasible 7 (-1) (by decide) (split_infeasible 48 (-2) (by decide) (transportCertifiedBox part_0 (by decide +kernel)) (split_infeasible 45 (-1) (by decide) (split_infeasible 26 (-2) (by decide) (transportCertifiedBox part_1 (by decide +kernel)) (transportCertifiedBox part_2 (by decide +kernel))) (transportCertifiedBox part_3 (by decide +kernel)))) (split_infeasible 48 (-2) (by decide) (split_infeasible 36 (-2) (by decide) (transportCertifiedBox part_4 (by decide +kernel)) (split_infeasible 33 (-2) (by decide) (transportCertifiedBox part_5 (by decide +kernel)) (split_infeasible 32 (-2) (by decide) (transportCertifiedBox part_6 (by decide +kernel)) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_7 (by decide +kernel)) (transportCertifiedBox part_8 (by decide +kernel)))))) (split_infeasible 6 (0) (by decide) (split_infeasible 24 (-1) (by decide) (split_infeasible 16 (-1) (by decide) (split_infeasible 21 (-2) (by decide) (transportCertifiedBox part_9 (by decide +kernel)) (split_infeasible 20 (-1) (by decide) (transportCertifiedBox part_10 (by decide +kernel)) (transportCertifiedBox part_11 (by decide +kernel)))) (transportCertifiedBox part_12 (by decide +kernel))) (split_infeasible 38 (-3) (by decide) (transportCertifiedBox part_13 (by decide +kernel)) (split_infeasible 43 (-1) (by decide) (split_infeasible 21 (0) (by decide) (split_infeasible 12 (-1) (by decide) (transportCertifiedBox part_14 (by decide +kernel)) (transportCertifiedBox part_15 (by decide +kernel))) (transportCertifiedBox part_16 (by decide +kernel))) (transportCertifiedBox part_17 (by decide +kernel))))) (split_infeasible 47 (-1) (by decide) (transportCertifiedBox part_18 (by decide +kernel)) (transportCertifiedBox part_19 (by decide +kernel))))))

end LightsOutBounds.N29.Wide

end

section

namespace LightsOutBounds.N9.Wide

def low : Array ℤ := #[1,1,1,-6,1,1,-6,-6,-5,-5,-6,1,-6,-5,-5,1,-6,-5,-5,-6,-5,-5,-6,-6,-5,1,-6,-6,-5,-5,-6,-6,-6,-5,-5,-6,-5,-5,-6,-5,-5,-5,-6,-6,-5,-5,-6,-5,-5,-6,-5,-6,-6,-5,-6]
def high : Array ℤ := #[5,5,5,6,5,5,6,6,5,5,6,5,6,5,5,5,6,5,5,6,5,5,6,6,5,5,6,6,5,5,6,6,6,5,5,6,5,5,6,5,5,5,6,6,5,5,6,5,5,6,5,6,6,5,6]
def bounds : Box 55 := fun j => (low[j.val]!, high[j.val]!)

namespace Transfer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cols : Array ℕ := #[0x0, 0x4, 0xf, 0xb, 0x32, 0x33, 0x2e, 0x2f, 0x21, 0x8, 0x7, 0x11, 0xd, 0x17, 0x1b, 0x19, 0x35, 0x1d, 0x1a, 0x2c, 0x24, 0x34, 0x12, 0xa, 0xe, 0x23, 0x31, 0x30, 0x2b, 0x28, 0x2, 0x27, 0x26, 0x2a, 0x29, 0x22, 0x16, 0x15, 0x14, 0x13, 0xc, 0x10, 0x3, 0x25, 0x1e, 0x2d, 0x9, 0x18, 0x6, 0x5, 0x1c, 0x1, 0x36, 0x1f, 0x20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inverseCols : Array ℕ := #[0x0, 0x33, 0x1e, 0x2a, 0x1, 0x31, 0x30, 0xa, 0x9, 0x2e, 0x17, 0x3, 0x28, 0xc, 0x18, 0x2, 0x29, 0xb, 0x16, 0x27, 0x26, 0x25, 0x24, 0xd, 0x2f, 0xf, 0x12, 0xe, 0x32, 0x11, 0x2c, 0x35, 0x36, 0x8, 0x23, 0x19, 0x14, 0x2b, 0x20, 0x1f, 0x1d, 0x22, 0x21, 0x1c, 0x13, 0x2d, 0x6, 0x7, 0x1b, 0x1a, 0x4, 0x5, 0x15, 0x10, 0x34]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows : Array ℕ := #[0x0, 0x95, 0x9a, 0xf, 0xc4, 0x51, 0x5e, 0xcb, 0x32, 0xa7, 0xa8, 0x3d, 0xf6, 0x63, 0x6c, 0xf9, 0x84, 0x11, 0x1e, 0x8b, 0x40, 0xd5, 0xda, 0x4f, 0xb6, 0x23, 0x2c, 0xb9, 0x72, 0xe7, 0xe8, 0x7d, 0x86, 0x13, 0x1c, 0x89, 0x42, 0xd7, 0xd8, 0x4d, 0xb4, 0x21, 0x2e, 0xbb, 0x70, 0xe5, 0xea, 0x7f, 0x2, 0x97, 0x98, 0xd, 0xc6, 0x53, 0x5c, 0xc9, 0x30, 0xa5, 0xaa, 0x3f, 0xf4, 0x61, 0x6e, 0xfb, 0x16, 0x83, 0x8c, 0x19, 0xd2, 0x47, 0x48, 0xdd, 0x24, 0xb1, 0xbe, 0x2b, 0xe0, 0x75, 0x7a, 0xef, 0x92, 0x7, 0x8, 0x9d, 0x56, 0xc3, 0xcc, 0x59, 0xa0, 0x35, 0x3a, 0xaf, 0x64, 0xf1, 0xfe, 0x6b, 0x90, 0x5, 0xa, 0x9f, 0x54, 0xc1, 0xce, 0x5b, 0xa2, 0x37, 0x38, 0xad, 0x66, 0xf3, 0xfc, 0x69, 0x14, 0x81, 0x8e, 0x1b, 0xd0, 0x45, 0x4a, 0xdf, 0x26, 0xb3, 0xbc, 0x29, 0xe2, 0x77, 0x78, 0xed, 0x12, 0x87, 0x88, 0x1d, 0xd6, 0x43, 0x4c, 0xd9, 0x20, 0xb5, 0xba, 0x2f, 0xe4, 0x71, 0x7e, 0xeb, 0x96, 0x3, 0xc, 0x99, 0x52, 0xc7, 0xc8, 0x5d, 0xa4, 0x31, 0x3e, 0xab, 0x60, 0xf5, 0xfa, 0x6f, 0x94, 0x1, 0xe, 0x9b, 0x50, 0xc5, 0xca, 0x5f, 0xa6, 0x33, 0x3c, 0xa9, 0x62, 0xf7, 0xf8, 0x6d, 0x10, 0x85, 0x8a, 0x1f, 0xd4, 0x41, 0x4e, 0xdb, 0x22, 0xb7, 0xb8, 0x2d, 0xe6, 0x73, 0x7c, 0xe9, 0x4, 0x91, 0x9e, 0xb, 0xc0, 0x55, 0x5a, 0xcf, 0x36, 0xa3, 0xac, 0x39, 0xf2, 0x67, 0x68, 0xfd, 0x80, 0x15, 0x1a, 0x8f, 0x44, 0xd1, 0xde, 0x4b, 0xb2, 0x27, 0x28, 0xbd, 0x76, 0xe3, 0xec, 0x79, 0x82, 0x17, 0x18, 0x8d, 0x46, 0xd3, 0xdc, 0x49, 0xb0, 0x25, 0x2a, 0xbf, 0x74, 0xe1, 0xee, 0x7b, 0x6, 0x93, 0x9c, 0x9, 0xc2, 0x57, 0x58, 0xcd, 0x34, 0xa1, 0xae, 0x3b, 0xf0, 0x65, 0x6a, 0xff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pins : Array ℕ := #[0x0, 0x1, 0x2, 0x3, 0x4, 0x9, 0x11, 0x1f]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rowMasks : Array ℕ := #[0x0, 0x5665a578c0fda1, 0x5f5ece2d3c80c2, 0x93b6b55fc7d63, 0x64e5004da8e904, 0x3280a5356814a5, 0x3bbbce609469c6, 0x6dde6b18549467, 0x6f760831313008, 0x3913ad49f1cda9, 0x3028c61c0db0ca, 0x664d6364cd4d6b, 0xb93087c99d90c, 0x5df6ad045924ad, 0x54cdc651a559ce, 0x2a8632965a46f, 0x7447f041c1c1f0, 0x22225539013c51, 0x2b193e6cfd4132, 0x7d7c9b143dbc93, 0x10a2f00c6928f4, 0x46c75574a9d555, 0x4ffc3e2155a836, 0x19999b59955597, 0x1b31f870f0f1f8, 0x4d545d08300c59, 0x446f365dcc713a, 0x120a93250c8c9b, 0x7fd4f83d5818fc, 0x29b15d4598e55d, 0x208a361064983e, 0x76ef9368a4659f, 0x7878007e01fe00, 0x2e1da506c103a1, 0x2726ce533d7ec2, 0x71436b2bfd8363, 0x1c9d0033a91704, 0x4af8a54b69eaa5, 0x43c3ce1e9597c6, 0x15a66b66556a67, 0x170e084f30ce08, 0x416bad37f033a9, 0x4850c6620c4eca, 0x1e35631accb36b, 0x73eb080298270c, 0x258ead7a58daad, 0x2cb5c62fa4a7ce, 0x7ad06357645a6f, 0xc3ff03fc03ff0, 0x5a5a554700c251, 0x53613e12fcbf32, 0x5049b6a3c4293, 0x68daf07268d6f4, 0x3ebf550aa82b55, 0x37843e5f545636, 0x61e19b2794ab97, 0x6349f80ef10ff8, 0x352c5d7631f259, 0x3c173623cd8f3a, 0x6a72935b0d729b, 0x7acf84359e6fc, 0x51c95d3b991b5d, 0x58f2366e65663e, 0xe979316a59b9f, 0x7f80007ffe0000, 0x29e5a5073efda1, 0x20dece52c280c2, 0x76bb6b2a027d63, 0x1b65003256e904, 0x4d00a54a9614a5, 0x443bce1f6a69c6, 0x125e6b67aa9467, 0x10f6084ecf3008, 0x4693ad360fcda9, 0x4fa8c663f3b0ca, 0x19cd631b334d6b, 0x7413080367d90c, 0x2276ad7ba724ad, 0x2b4dc62e5b59ce, 0x7d2863569ba46f, 0xbc7f03e3fc1f0, 0x5da25546ff3c51, 0x54993e13034132, 0x2fc9b6bc3bc93, 0x6f22f0739728f4, 0x3947550b57d555, 0x307c3e5eaba836, 0x66199b266b5597, 0x64b1f80f0ef1f8, 0x32d45d77ce0c59, 0x3bef362232713a, 0x6d8a935af28c9b, 0x54f842a618fc, 0x56315d3a66e55d, 0x5f0a366f9a983e, 0x96f93175a659f, 0x7f80001fffe00, 0x519da5793f03a1, 0x58a6ce2cc37ec2, 0xec36b54038363, 0x631d004c571704, 0x3578a53497eaa5, 0x3c43ce616b97c6, 0x6a266b19ab6a67, 0x688e0830cece08, 0x3eebad480e33a9, 0x37d0c61df24eca, 0x61b5636532b36b, 0xc6b087d66270c, 0x5a0ead05a6daad, 0x5335c6505aa7ce, 0x55063289a5a6f, 0x73bff0403e3ff0, 0x25da5538fec251, 0x2ce13e6d02bf32, 0x7a849b15c24293, 0x175af00d96d6f4, 0x413f5575562b55, 0x48043e20aa5636, 0x1e619b586aab97, 0x1cc9f8710f0ff8, 0x4aac5d09cff259, 0x4397365c338f3a, 0x15f29324f3729b, 0x782cf83ca7e6fc, 0x2e495d44671b5d, 0x277236119b663e, 0x711793695b9b9f, 0x7fffff80000000, 0x299a5af8c0fda1, 0x20a131ad3c80c2, 0x76c494d5fc7d63, 0x1b1affcda8e904, 0x4d7f5ab56814a5, 0x444431e09469c6, 0x12219498549467, 0x1089f7b1313008, 0x46ec52c9f1cda9, 0x4fd7399c0db0ca, 0x19b29ce4cd4d6b, 0x746cf7fc99d90c, 0x220952845924ad, 0x2b3239d1a559ce, 0x7d579ca965a46f, 0xbb80fc1c1c1f0, 0x5dddaab9013c51, 0x54e6c1ecfd4132, 0x28364943dbc93, 0x6f5d0f8c6928f4, 0x3938aaf4a9d555, 0x3003c1a155a836, 0x666664d9955597, 0x64ce07f0f0f1f8, 0x32aba288300c59, 0x3b90c9ddcc713a, 0x6df56ca50c8c9b, 0x2b07bd5818fc, 0x564ea2c598e55d, 0x5f75c99064983e, 0x9106ce8a4659f, 0x787fffe01fe00, 0x51e25a86c103a1, 0x58d931d33d7ec2, 0xebc94abfd8363, 0x6362ffb3a91704, 0x35075acb69eaa5, 0x3c3c319e9597c6, 0x6a5994e6556a67, 0x68f1f7cf30ce08, 0x3e9452b7f033a9, 0x37af39e20c4eca, 0x61ca9c9accb36b, 0xc14f78298270c, 0x5a7152fa58daad, 0x534a39afa4a7ce, 0x52f9cd7645a6f, 0x73c00fbfc03ff0, 0x25a5aac700c251, 0x2c9ec192fcbf32, 0x7afb64ea3c4293, 0x17250ff268d6f4, 0x4140aa8aa82b55, 0x487bc1df545636, 0x1e1e64a794ab97, 0x1cb6078ef10ff8, 0x4ad3a2f631f259, 0x43e8c9a3cd8f3a, 0x158d6cdb0d729b, 0x785307c359e6fc, 0x2e36a2bb991b5d, 0x270dc9ee65663e, 0x71686c96a59b9f, 0x7ffffffe0000, 0x561a5a873efda1, 0x5f2131d2c280c2, 0x94494aa027d63, 0x649affb256e904, 0x32ff5aca9614a5, 0x3bc4319f6a69c6, 0x6da194e7aa9467, 0x6f09f7cecf3008, 0x396c52b60fcda9, 0x305739e3f3b0ca, 0x66329c9b334d6b, 0xbecf78367d90c, 0x5d8952fba724ad, 0x54b239ae5b59ce, 0x2d79cd69ba46f, 0x74380fbe3fc1f0, 0x225daac6ff3c51, 0x2b66c193034132, 0x7d0364ebc3bc93, 0x10dd0ff39728f4, 0x46b8aa8b57d555, 0x4f83c1deaba836, 0x19e664a66b5597, 0x1b4e078f0ef1f8, 0x4d2ba2f7ce0c59, 0x4410c9a232713a, 0x12756cdaf28c9b, 0x7fab07c2a618fc, 0x29cea2ba66e55d, 0x20f5c9ef9a983e, 0x76906c975a659f, 0x7807ff81fffe00, 0x2e625af93f03a1, 0x275931acc37ec2, 0x713c94d4038363, 0x1ce2ffcc571704, 0x4a875ab497eaa5, 0x43bc31e16b97c6, 0x15d99499ab6a67, 0x1771f7b0cece08, 0x411452c80e33a9, 0x482f399df24eca, 0x1e4a9ce532b36b, 0x7394f7fd66270c, 0x25f15285a6daad, 0x2cca39d05aa7ce, 0x7aaf9ca89a5a6f, 0xc400fc03e3ff0, 0x5a25aab8fec251, 0x531ec1ed02bf32, 0x57b6495c24293, 0x68a50f8d96d6f4, 0x3ec0aaf5562b55, 0x37fbc1a0aa5636, 0x619e64d86aab97, 0x633607f10f0ff8, 0x3553a289cff259, 0x3c68c9dc338f3a, 0x6a0d6ca4f3729b, 0x7d307bca7e6fc, 0x51b6a2c4671b5d, 0x588dc9919b663e, 0xee86ce95b9b9f]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def idx (j : Fin 55) : Fin 55 := Fin.ofNat 55 cols[j.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def idxInv (j : Fin 55) : Fin 55 := Fin.ofNat 55 inverseCols[j.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def row (s : Fin 256) : Fin 256 := Fin.ofNat 256 rows[s.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pin (i : Fin 8) : Fin 55 := Fin.ofNat 55 pins[i.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def basis (i : Fin 8) : Fin 256 := Fin.ofNat 256 (2^i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flip (i : Fin 8) (s : Fin 256) : Fin 256 := Fin.ofNat 256 (s.val ^^^ 2^i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def msk (s : Fin 256) : ℕ := rowMasks[s.val]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sign (m j : ℕ) : ℤ := if m.testBit j then -1 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def perm : Fin 55 ≃ Fin 55 := ⟨idx, idxInv, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem perm_apply (i : Fin 55) : perm i = idx i := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sign_xor (m m' i : ℕ) : sign (m ^^^ m') i = sign m i * sign m' i := by
  simp only [sign, Nat.testBit_xor]
  cases m.testBit i <;> cases m'.testBit i <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem flip_sign (i : Fin 8) (s : Fin 256) (j : Fin 55) :
    N29.signs (flip i s) j = N29.signs s j * N29.signs (basis i) j := by
  have ht : ∀ a : Fin 256, ∀ b : Fin 55, N29.signs a b = sign (msk a) b.val := by decide +kernel
  have hf : ∀ i : Fin 8, ∀ s : Fin 256, msk (flip i s) = msk s ^^^ msk (basis i) := by decide +kernel
  simp only [ht, hf, sign_xor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Feasible (x : Fin 55 → ℤ) : Prop :=
  (∀ j, -(N29.Wide.bounds j).2 ≤ x j ∧ x j ≤ (N29.Wide.bounds j).2) ∧
  (∀ j, x j % 2 = N29.parity j % 2) ∧
  ∀ s, -6 ≤ ∑ j, N29.signs s j * x j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem twist {x : Fin 55 → ℤ} (hx : Feasible x) (i : Fin 8) :
    Feasible (fun j => N29.signs (basis i) j * x j) := by
  obtain ⟨hb, hp, hs⟩ := hx
  have hsides : ∀ a : Fin 8, ∀ j : Fin 55,
      N29.signs (basis a) j = 1 ∨ N29.signs (basis a) j = -1 := by decide +kernel
  refine ⟨fun j => ?_, fun j => ?_, fun s => ?_⟩
  · rcases hsides i j with h | h <;> simp only [h, one_mul, neg_one_mul]
    · exact hb j
    · obtain ⟨_,_⟩ := hb j
      omega
  · rcases hsides i j with h | h <;> simp only [h, one_mul, neg_one_mul]
    · exact hp j
    · have := hp j
      omega
  · simpa only [flip_sign, mul_assoc] using hs (flip i s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalize {x : Fin 55 → ℤ} (hx : Feasible x) :
    ∃ y, Feasible y ∧ ∀ i, 0 ≤ y (pin i) := by
  have hpin : ∀ i j : Fin 8, N29.signs (basis i) (pin j) = if i=j then -1 else 1 := by decide +kernel
  suffices hh : ∀ t : Finset (Fin 8), ∃ y, Feasible y ∧ ∀ i ∈ t, 0 ≤ y (pin i) by
    obtain ⟨y,hy,h⟩ := hh Finset.univ
    exact ⟨y,hy,fun i => h i (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp⟩
  | insert i t hi ih =>
    obtain ⟨y,hy,ht⟩ := ih
    by_cases h : 0 ≤ y (pin i)
    · exact ⟨y,hy, by simpa [h] using ht⟩
    · refine ⟨_,twist hy i, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hpin, if_pos rfl, neg_one_mul]
        omega
      · have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
        rw [hpin, if_neg hne, one_mul]
        exact ht j hj

end Transfer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infeasible_of_29
    (bad : Infeasible N29.signs 6 N29.parity N29.Wide.bounds) :
    Infeasible N9.signs 6 N9.parity N9.Wide.bounds := by
  intro x hb hp hrows
  let y : Fin 55 → ℤ := fun j => x (Transfer.idx j)
  have data : ∀ j : Fin 55,
      -(N29.Wide.bounds j).2 ≤ (N9.Wide.bounds (Transfer.idx j)).1 ∧
      (N9.Wide.bounds (Transfer.idx j)).2 ≤ (N29.Wide.bounds j).2 ∧
      N9.parity (Transfer.idx j) % 2 = N29.parity j % 2 := by decide +kernel
  have signs : ∀ s : Fin 256, ∀ j : Fin 55,
      N29.signs s j = N9.signs (Transfer.row s) (Transfer.idx j) := by decide +kernel
  have hy : Transfer.Feasible y := by
    refine ⟨fun j => ⟨(data j).1.trans (hb _).1, (hb _).2.trans (data j).2.1⟩,
      fun j => (hp _).trans (data j).2.2, fun s => ?_⟩
    calc
      -6 ≤ ∑ j, N9.signs (Transfer.row s) j * x j := hrows _
      _ = ∑ j, N29.signs s j * y j := by
        simpa only [signs, y, Transfer.perm_apply] using
          (Equiv.sum_comp Transfer.perm (fun j => N9.signs (Transfer.row s) j * x j)).symm
  obtain ⟨v,⟨box,par,rows⟩,pins⟩ := Transfer.normalize hy
  apply bad v (fun j => ?_) par rows
  refine ⟨?_,(box j).2⟩
  have bp : ∀ j : Fin 55, (N29.Wide.bounds j).1 = -(N29.Wide.bounds j).2 ∨
      ((N29.Wide.bounds j).1 = 1 ∧ N29.parity j % 2 = 1 ∧ ∃ i, Transfer.pin i = j) := by decide +kernel
  rcases bp j with h | ⟨h,p,⟨i,hi⟩⟩
  · rw [h]
    exact (box j).1
  · have hv := pins i
    rw [hi] at hv
    have hpv := par j
    omega

end LightsOutBounds.N9.Wide

end

section

namespace LightsOutBounds.N16.Wide

def low : Array ℤ := #[1,1,-6,1,1,-5,-5,-6,1,-6,-5,-5,1,-6,-6,-6,-6,-6,-5,-5,-5,-6,-6,-5,1,-6,-5,-6,-5,-5,-5,-6,-6,-6,-6,-5,1,-6,-5,-6,-5,-6,-5,-5,-6,-6,-5,-6,-6,-6,-6,-6,-6,-5,-5,-5,-5,-5,-6,-5]
def high : Array ℤ := #[5,5,6,5,5,5,5,6,5,6,5,5,5,6,6,6,6,6,5,5,5,6,6,5,5,6,5,6,5,5,5,6,6,6,6,5,5,6,5,6,5,6,5,5,6,6,5,6,6,6,6,6,6,5,5,5,5,5,6,5]
def bounds : Box 60 := fun j => (low[j.val]!, high[j.val]!)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_0 : Infeasible signs 6 parity (traceBox 5 0x28c5e4ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011010107100001110107100111000007110701177077 0xbc5bbbbccccccbccb5cbcbcbbccccbbbcbcb5ccbbbccc6cbbbcbc5bbbcbb 0x284cc852226c2d8d02593cb44e1a305989acd2849b0905d6a5c71a7182966abd6b22125865a21129824d2ccc0261
    #[
  0xc00003602001809018004040010080040401800004400000010004080380912c80905a04434381c,
  0x108186618a0370004c0d5c10a050e820f0d885980445944c0132159802606330498107411b800f389805d0270122e471e00341260008013200f011a88590c3c00f8d60002e0ef200b81175073207c292133496962c,
  0xc8c40e9431086c36e00de80270132502401b15501c900350067a404003a8024ab20dd6286221b046c80e8019eec3c4b48867305810740cb182c08625afce5420d9201280c42da0c76b076304c0a83c6276460077ca52d,
  0x1b80b2846e01360134006008e008e126c4201cc90214010018e803a08408864564806e0a622080006000c08808b2409204b5007410181134ac200e813d84408c401c324309f955c9626,
  0x2128a28282882b92fdabe160c,
  0xfde0dd8f48a803f0c911ef06ecf203c2512,
  0x1fc18b9e0c503173c1bbbe160c,
  0x128441c616448bbdc17150e232b21512,
  0x46e37036e45c0608,
  0x3c6800e5833c2d787903821f143e180341613,
  0x11820b1c4c580062c1a28e0014b863098b5c1614,
  0xf3f03d03ef3e0608,
  0xe0e1d602a66c8070ea825334160e,
  0x28402ce30304cc0708,
  0x11391372352340608,
  0x10c3071600148240e2071f08002564158e3e1614,
  0xe44e46d48d3e0608,
  0x3148803423805aa22200c4a7302b411015828a8042b325e808ab0759174451a,
  0x177a0d71035c08183c91855895a7d7e1514,
  0x70873e5885c86846ba6806be0610,
  0x5845be80482e3143424104380610
]
    (by decide +kernel) (by decide +kernel)

theorem part_1 : Infeasible signs 6 parity (traceBox 6 0x16828d5e4ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011010107100001110107100111000007110707177077 0xbc5bbbbccccccbccb5c5cbcbbccccbbbcbcb5ccbbbccc6cbbbcbcbbbbcbb 0x101c3154a9514bac4065e211758246e0177ac7
    #[
  0x6040666060807640808,
  0x1426182c0836052e0808,
  0xf82d40f82d00608,
  0xa81ea002a085401602e900142378242862c04c6596033d05000c8452f47210a370590021403783370d364054816005800b011bc031bef5104031084b20a6f0c9a096000ab2150936734e910069629,
  0x5c8a64011403d02540137002808c8210826408643ad414b828f00b8035800c02d25bec0860391066d0690284143680df052e0bac10614103886299024304645486e884910da9625,
  0x82010210608410080414810f91102412104806180281808c14600448080080c50361d,
  0x40bc1b0000000c4230a338a02002806050100349c10c40b01b07001012c018022824b02086205698d11881383504e0be5624,
  0x2f0580868d019415340cb00ca0904094c64118564af24488a98380e08ca35e437984ad0f0844fc40700567104194c04f8d3f23db3240807084849b211cf232c81c78cae123ea525,
  0x4080468040805660808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_2 : Infeasible signs 6 parity (traceBox 8 0x6c0cd968a8d5e4ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011070107100001110107100111000007110707177077 0xbc5bbbbcccc6cbccb5cbcbcbbccccbbb6bcb5ccbbbccc6cbbbcbcbbbbcbb 0xe9c3336cbb5a28b6491582375c88d626554a1aca648ccd123762680f2953868c2b96b2ad55ead72c50932120bac70c5d6b34524510a9432650894db38257200daaef
    #[
  0x8020522980211820230a419000010462800211020010c4197ca208001a306ca8041c74461c,
  0x14101e614201e40708,
  0x72814a052816a0708,
  0x42608048082809098040440048810208080c5e30110f64262350ba3618,
  0xb026f196010000545161ac82b2042c2b20590e2c1109c8528b252c1a40a85c05666f09bcc4d1af48b222c8258705622c421421516c869003d4885905749523,
  0x4300e4a0000882164001a094b48018984410181b0138712430169c108a12c8010e241a451f,
  0x54082818043090000090008ec97b8621206470467804e40950109c80082607986040c514168638225521,
  0x104200b082c008850404b80a121088605a0f21c84805825c0e1f182ce0b4c22201640b9502ce569c5020b8322a822040bd188156842e0c16b170e229aa520,
  0xc203e60c103d60708,
  0x19d82829c07940792205c206282ba1c1a2610,
  0x14056d39c123ab09057c88d2134250f,
  0xec182b0000c660c15904565124028c00a9ca071a0b30da3615,
  0x10a86b818a84ae0708,
  0xa6805c02682380708,
  0xb40546284b46e04100cc23483422863ca74210a2863c41c829138c1005cc1183d4114298e04108e070c6e0234c35634028e6841005db38ea3a1327527,
  0x3fff5471c5005ecc22f6705c70c4a5eb0bc7108097a39a12828e370884bb625ec0025e886d08394258a17b31155506a12d20bd9c017b3212f614097a2825e8ce38b105ecc20e383897b007ffe112f600e38b6897b0476830a84b4417b329684732f6521fffa4471b08e38bb1527,
  0xa2120890400a1105c42501904b8200289c440511a286e8c20088408d111049039721507a4520,
  0x122080008806018061b0062b8820308218a0481202d814e389aa28800100430804000900783a461e,
  0x800c8c8482988c443430840892a0883e8930322613,
  0x2b081b02c40c16890d0428d002001fd416a032060fca7642044ad644044a568e2b00320a0dae0b4ec88a2d4ae3c216980b482d6604462b0e28c068c63b06c88c5f8e5f84146808ceb524,
  0x1f61f81f61dc0608,
  0x8d1a1028858e2231352768d1bd06351cc0d04586242518,
  0xe61988010c20900ee013c367047c8061004a2890030809a02c6713c24d10695058504821c380e404b00b1a0b384b0042223c21c08ee104a10e021e541d084bc34c4b590711079205b8a527,
  0x706e09c0a8010a602c0a01e00a0600981702805c0d016026080198140021464885703214c1884156a29489853324721,
  0x139e400f422291700122e00068a105170204a1d021a2801a28610ae600917003a5aa0645c01422de022e0421a2816ae62048b8008d14093d0888ae622868a019e844f08b7ae68a10022de208b80122e008573008ae615845bc53d088445c0348b8070d14011170371624,
  0x30045022c611080319c4529c680818118c4b489a6804c1b8089145203152150e811102320480284ee280c560ca5524,
  0x90d221464009004088058060523941403704011c8106e04a3883008120c084105e905e2142086d11e30470be324678430b25624,
  0x219108e43a151482085320440040791c110b61314a8040ba043a3617,
  0x86888e820285820a1058e28e1112088276b22612,
  0x12e7801a13081f48052ca11075c3018010e5740fba210684c9c27714691866c3739aba48119919d02544c4518e03c230e4081f48ecb643b6ec6218c500efe683b52601cac018c538be58b00328361b8410f2709f0d61a130843c845418025cf4ef282406d80a228cc8684cb1527
]
    (by decide +kernel) (by decide +kernel)

theorem part_3 : Infeasible signs 6 parity (traceBox 8 0x6c2cd968a8d5e4ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100008010011070107100001110107100111000007110707177077 0xbc5bbbbccccccbccb5cbcbcbbccccbbb6bcb5ccbbbccc6cbbbcbcbbbbcbb 0xd9a38764d8d82e58a955245686a175b0f4ca2d22240c6d6e9e45671219a5de6152964465091059aa94728b54e31758a10d157686442b5c20257687c0265
    #[
  0x82026808202d60708,
  0x8181040048346041000409183860710,
  0x81021110316101800204483b60710,
  0x8da8d88da8da0608,
  0x18a158fd38147b030e191c243404010704a85b77e2517,
  0x4e5f4bc08c882a1a88842721840088711088cc4310104482221b91004124a1c8a22020e9384521,
  0x544cc2587c004cc4c74a8e50101ec40e0386c0024e4c9c0e0216d06872351d,
  0x123e820e070a8c8902969f1a86820884068a961296521a2617,
  0xc283600c283d20708,
  0xc283640c283d00708,
  0x341892635189860708,
  0x11a1dbc1e0da40608,
  0x2518d262418da20708,
  0x406101840a10900708,
  0x28384560838cc40708,
  0xc4680034c885040a8880006582054cb11381614,
  0x506a0a01b0350a61a4208410c21142a03204a1440a03a02208c0381502608c308230623c40803484471d,
  0xc3100404e0e0100160e8180388101424880203504808408852006084110120240c01989186471b,
  0xc1a0270720c00283206011c080f11040843b07000c09409020042080198340800581989086471b,
  0x44084b820702259425864b886a182d167202ba089f86168543820e84888088971d833f84070a1690e08290800e8c72080700ba0384063500ec043c80a700a3839b08980c668a799a85223c823ceea627,
  0xc82984284028c088082102c9804840308028a10823e853a322619,
  0x840a300940a860708,
  0xa0a98c0b5402081015000208040880a0938812120108040a8622400009020050283109413b84116e4620,
  0x19004010341902415000210cc221a8131202a060270040e1a0100180c0605290371a,
  0x840a4828402ae0708,
  0x2829808a808a0708,
  0x8a801c00282d00708,
  0x2826a002829808a804a08a800a0710
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_4 : Infeasible signs 6 parity (traceBox 7 0xcdd68a8d5e4ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011070107100001118107100111000007110707177077 0xbc5bbbbccccccbccb5cbcbcbbccccbbbcbcb5ccbbbccc6cbbbcbcbbbbcbb 0x80c1190b690488c02b9
    #[
  0x4e01ba04f01b40708,
  0x10a860180009c1e9692028600891e420a86829b02b88a842a0ab2261a,
  0x410001280004094e8c5b20c000840800d4270f,
  0xa26022c02260b300808,
  0xa38c6c1138a660708
]
    (by decide +kernel) (by decide +kernel)

theorem part_5 : Infeasible signs 6 parity (traceBox 5 0x2d05e6ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010011010107100001110107100111000007110701177077 0xbcbbbbbccccccbccb5c5cbcbbccccbbbcbcb5ccbbbccc6cbbbcbcbbbbcbb 0x78e1a5166146b052c87ca12203860a59a215ab050c1012f16b6af5af8048aa5577ac7
    #[
  0x43c0438043405360808,
  0x1500180d416010300606443180a318612204180b905a828c9183831ca80440840b91061c301600a78c8880c33441a15c884403c30810a9ac020670c54aae7626,
  0xd9e4212280022f416f3701687c4765e02e3cc087db08bf01089333048a0486820a1a08839d61848a122a5e3c065c0790f09687c2a61f02d65c40cc66015816bfad0988c7631c41048a0294a251b3d008682112ffd69a03293ac263bdb28790c4117c2158592413c09458080ac27175f2f1529,
  0x2380a3602340b320808,
  0x6360626063607360808,
  0x2446e41a4407c20502a61c3887c35d847c01f007c33916293ae847c08f4014129853701f063e81f023e18a5e7c399c891139113818a4ce4e851a3e40a407cf851a9525,
  0x102180a06780204106c86100c80012f048002008048868a6408600182f8010510860038021c38230240259e19e18e884380e96cca1a4ecc6625,
  0x142e0834082e15240808,
  0x1820020205036000006036131c02c102004084e6020e06c200115184120805430461e099667200195e3624,
  0x4080468040805660808,
  0x6080666060407660808,
  0x741c1828c16f40370bcc6bb09e4204092944f29980ef6048c1625f0a2501986e101e40f38ba822530f1cbb615085d18944fd00dc24f5a5544180a56294928c703247e9526,
  0xb1a40118041000210880174c49188e1204433840d10401104a109401300ed0044902360084215ac4159f6018ce439860e09c5528,
  0x5e812882f506f409bc07304600048103812c023b183a08b02248024012800cc06b826f647603f005182a30876228c024a4f505ea0b98190842c383a3a14533946f000c094420ac20e381cb83910e9a962a,
  0x11bba181a608381511db1043eae012f8423b6208d3258d325105c5c5a2ff04894c680aaa3c358b6ae8059e70680aa01db1003eae2027958bc0d2827940171781225144f2d085c5c438151834c483b62005c5c834c97041fa434c9b8ab8c006983083f4c34c93876c2f1526,
  0x42e1824182e052c0808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_6 : Infeasible signs 6 parity (traceBox 6 0x1462d15e6ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010011070107100001110107100111000007110701177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcbcb5ccbbbccc6cbbbcbc5bbbcbb 0x12203862f714b3422d768a21318608b5c135358ed0c0245
    #[
  0xae023612d04340708,
  0x103ef20f3f03c0608,
  0x83f74073f81c0608,
  0xe5c4d5809aaa10e50045427ea9f92d03002800e400806a1e251c,
  0x87198c27500d4247346005a008c475008cc6c1b844871069ac610d50f44144011243c81a516a0350044a4710b0e080a404d810f805a2419d690a1c275aaacae169fa27e238749528,
  0xed83380ed83340708,
  0x31efc66ef82058c4c852a03a428658c600ddf080b18082c60c377c60b18c70a5510ddf260b181bfcf0063df1e119d4bca621e84541631010a51c4dad20b18c00b18390a5024294102c6000b185af29802c6300ddf02bca67858c4a0b186936b4e377c7b4b609156e20b18eb1527,
  0x2c9a0612c7284b1ca2ef20314c006749109639670ad1177952258e1152087231610e1596963d18e158ec5300233647520953d08c60963699d24a258e60e15842ef208258c6258e08e1592258e2aa410067491177956385618258d641ba7a7e81ec53022c9a0409630906eab1527,
  0x4180438045805160808,
  0x10d049410d04740708
]
    (by decide +kernel) (by decide +kernel)

theorem part_7 : Infeasible signs 6 parity (traceBox 9 0x36061ccc946ad15e6ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010011070107100001110107100111000007110707177077 0xbcbbbbbcccc6cbccb5cbcbcbbccccbbbcb6b5ccbbbccc6cbbbcb6bbbbcbb 0xe9c2ef6cd19305cbb562a57aa152ab56cad0d322d4898d1205da87d829e51671229a486b34c16284882ef1ca2c62b566ed14524f1088c304572a94124300995a1a97
    #[
  0xe888508d61e5e0e84885c0e88845e260f,
  0x30200100001500300a2cc4184a0800ac630240420841108210829f5084128821c2508108000e0020309010411685621,
  0x40582410050986412714c844f0022001020289982c100511064126314c280042184c361e,
  0x2c033702c813783ea006f0216037818580de196418b044282584c5852c80378042fa7039bc064022c3059296017a806f0e16c16012c2e961d,
  0x200d0001be03302510e7001d0016045800745a5c11282640440683611f462c086f506e50208254037486e7020e0d905c083606fce2e016100ccd2e90047840086fb1e32a524,
  0x30d418032a80c62040a88d46135084046413888406e4e8254441112804f8a01844da6c021c0384522,
  0x4a0ec60544012030c0fb4018c09f001804e00398670090c0e4a00c401286252d361b05312da24195c179c87000317c4888f430c363e0030006014aae9620,
  0x130804c0e6a0080c4671220c12111787c1a441119cc06e678846601380b032451c,
  0x40c980400e02907600480104100e0880a30010640240670849449813000602210e408104b0030258b51c10a3c22200985024140186623,
  0x81a014080041d00c1a0045a0640a060220284102230058090a405a2010323718,
  0x4083b6811b11c0038004c805e02980d2408b062321e429e83048c59118e40f2018066d79d0148c83ea08c18c040c053d0e321432086c02f045658741044032b09622,
  0x4021080672bc04180020b461220601146329003117e3083e260c4411c8302dc93b12f98023e8b2551f,
  0x2140c8102219018805628148e01210089202010008c6207800064043b801a0744a4c32361f,
  0x682a57856248560885019822414c02990cb88ba2484a220822a942c00960911a229ca881a461d,
  0xc0838447184a25b9ab1880514002f0fa34b0041884e21061039e018d448006408461c0c481826551f,
  0x26a13702421073108e005451f081500dc13304b3844c088e246426e04dc58628014c1598313020602940db805001500d880285ca184047c406634100a0630c7615ac36985630832a526,
  0x68a181393a30145049849d3e160e,
  0x130458ca00860b300000681a810f00702642483280821e5846040f4c4101412e98830d02284bc43201b9a8e50e316000222873619d2d38e7622,
  0x3f450c5180070061018411b1cf40050a1c20b31b445c181484d520412642b42472af92e6244920b0236853517024417d91320254a1650fdc282912644d912e9524,
  0x2c10ac8421003185380242824286530653063d02210016040a829b86481421002c3605000a841050748237827484590e8000160cac8eb24e428616002c24318a160a1ba6a622,
  0x100010000001cc0808,
  0x1706860615101690a416401480862c929a000c323a2615,
  0x2d9b8e65f200abb0486241c3120c963d0299552abb3035a80865f21aef30c2aec102ae81018d054827e304af8c1290609433450910c4832031926b5019018c290dfe080c44609418ec14835a78055d802aec1080c4a258e58abb0f1521,
  0x8210402206806a0081986400100649480ac32c4f9ca002509e1980086a00328c908a55c60840038561d,
  0x1abb05956243a06206b233110ede33906403c9684ab131c63ca31c8304804e36390600804c011d1c023a3945589005588e98f28131e50215610a818842ac4c007208a47471d0ede10390644ad806b23300c794f21dbcb40270f161f,
  0x11040440802020203a04040546008100206008588260209662716,
  0x4000098f0180400388e318209184750100a114c601c8b908612084504e4617,
  0x10a2131504c78022c1440430300e031340c84c8a001c8c404192c1e030d21132361c,
  0x12657ec6de04fd0aa401f80fd857c03f60548849963b034e01f843f14e85e73c15001f84d34aa53050294291249a72a43132806928d275f0869ad52302870a6ea522,
  0xa42352c00186a462403480881816406dc186345b908948924020be3506c2248a48cc488235b8312cc9585000a21841846f27521
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_8 : Infeasible signs 6 parity (traceBox 9 0x36161ccc946ad15e6ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100008010011070107100001110107100111000007110707177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcb6b5ccbbbccc6cbbbcb6bbbbcbb 0x3860a54e2189865da11118200a2d5eb2d
    #[
  0x2844a291aaa480a005c84c420b4886028b52aa48a413008cc42030484d6c130886166d13ae9784522,
  0x84634815a90872100d882060925a6210518405845008a408904100a62d5d190ee451d,
  0x3f82062180bc2101162be3e20610,
  0x2028008308640a8c41880828300180401c062088a2588228b904188502186c0102a38926580a178ae4621,
  0x220c368c590602901f862522029c080208000802098005809904368005845a860800f8804f00058c0404860079263f0a05820402080849852f80080e67803d82e28e3b06b88005820c8808269a8602e0029ca629,
  0x69e1c048010b0640803048a05251211484c010f0440c422900668ba01b2361a,
  0x6aa0b891504ab100288c0909ad264fc118707c2138244c44038accc4b0590132451d,
  0x44824f0a3f0e4f10b90654081faa3f0e248224821f820a022f0679864f000a06841849842f060f9059862f02740674061a02050b08864f000506b3ae1f8c2f020a0a05125406248c2f64a625
]
    (by decide +kernel) (by decide +kernel)

theorem part_9 : Infeasible signs 6 parity (traceBox 8 0x61ecc946ad15e6ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010011070107100001110107100111000007110787177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcb6b5ccbbbccc6cbbbcbcbbbbcbb 0x4880e18295db6956a215e864b2d9c223f0491402b9
    #[
  0x1002f6065e2560093828b00401770110040f3158008036204070c40683c118040f181e403c1310251b63e0bd811000ed1136022d1d9849b08d4103c30c1672026f40816100a9625,
  0x24b059e644158c0708,
  0x39cc0a5e88850a252102846243405902f9624911221a49106080229351406211a8e2451e,
  0xd4448c8084c40a68a445070e84802620340cb044856224ee244f8351b,
  0xdc637061b0a7c08dc08a821b0c3618dc6371ceb111408dc80d883701f2048c10d8c520436006c00d903705143180037446e0cdc08dc65a0a8a62ec04c459f0edd006eb298275b89626,
  0x1b8c8802a8aaa004041008c84101e68b1a7a208cc210ce9139dc4329e03d802510a9942214a201992775bbc0211220d1a4886a1000a911158c8a9521,
  0x1a20ce2309810cc230842466044008ca6331048827c32500864521a20c42531b2d007320875a24522,
  0xeec8cd08d6a20608,
  0x114809ec98a114802bc000fef02f39680114808cf642cf6850228ce0cf608228e6114820228c631b020b578011482a5cf240451034eec240d0184521e705829962c8af0028e0b02045119c160a40d02dbd284229148114595e01281144a0f1f1033d87011aa9d2a8485f3909b8cd1528,
  0x20b0898603188c0708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_10 : Infeasible signs 6 parity (traceBox 8 0x598ccd46ad15e6ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010011070107100001110187100111000007110707177077 0xbcbbbbbccccccbccb5cbc5cbbccccbbbcbcb5ccbbbccc6cbbbcbcbbbbcbb 0x2648c3d1295408acf24b3868c2c7088b4b24167ea9ca1220a94724f1887d968a10d8432a55521116af7040187a75
    #[
  0x472029802400285c82061111982251f8840aa0058be00051380080b92391d82461321c2e4520,
  0x17957ba7d07be0608,
  0x358b58b5835e0608,
  0x110c46023100426131998bc45230899840170d0046362989826d470ac424524d38bc451e,
  0x171c088d31260022134c65d04c800b00e8ab04b1e0173b1c03a72f108140b8069a08803a311882232c116d69d458478b9252085caf745b4017305d2f712f329524,
  0x5904379415002a3b22274907a00580c00105030b08400028080064d25bc00dc21ba042001400dc54d885819362378016054e182a33782bd1e9b24c63a98853002c18404960237b29626,
  0x41035829eb9840c35649ab8e0610,
  0x88150202160442001aa21c121208131e029a081e209e9a2617,
  0xa88b03722a301c828cd4e8112d182785181080040b7421049590a848c32a02c1ca806801001a0d61055c2a18804f1308d220153c89c7621,
  0x651ab44651eb65c278f0c841478e0900c842814f442823d4e1e0b80213104de51484c6cc584c509011c01329953518145028084ca70468c0327cc8028a0c8e9524,
  0xc54474454c4c0608,
  0x7d87f47d87cc0608,
  0x1022876448481f1c65814c00844140201d84a1a80c4c44c15880060a0048c44b0a47a07e39070200162a000410640c2e4626,
  0x40e25807a8038880901068609082f080402494820807f8604026084b80412861c0a738212c4aa0c5010100c090a12863a9c0b80738a8906128002009e0a5008090417022780170a040e31060916760c500ea629,
  0x81c40e0e3834590ac7100c1c08a0c267101a1615,
  0x1000c03809910c820000618e084806402e11c00e0c081400200d4800002269500402ec7542800118c7000009b10b0e901446931c70090b881184d5927153849804c6e7629,
  0x1099426380068762a0c2700c168b0ea2010382515,
  0x30304d60840ac60708,
  0x40a0020ac948d9ed7040b006290809eba2611,
  0x48a009e042a0015000b04262c1b1154002c000c300c2616
]
    (by decide +kernel) (by decide +kernel)

theorem part_11 : Infeasible signs 6 parity (traceBox 8 0x59accd46ad15e6ab98e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010011070707100001110187100111000007110707177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcbcb5ccbbbccc6cbbbcbcbbbbcbb 0x244481549e3868c2a561ea5cb23f289149101c31548a5decddac88486190fb5360a114582446cb4022d
    #[
  0x358b58b5835e0608,
  0x4007c24007d628464a28463e0610,
  0xbc2c01cbf40be0d8085f851f211e147c2c0685f00be117c7500c5f1a3e0a80847ad80697e50bc22fb45f397e59c045fb1800a3e617cc77ae10423e647c28f998031df117daa525,
  0xb075458f919a8040b380248038312181612,
  0xd3f21ed3f22e0608,
  0x38a184b03e784450c3859f2e160e,
  0x10409821c0a17100d8f80000b54028201060f0e8e498d100c85280e261b,
  0x92193141c0a4800c4030a1933ed4ae070543c25ac61c1af80de0c7886870be012513022c16446a20048d2b91e281c084924803ac01f422ca8533e04eba120e9524,
  0x1066180f221948008c45d902398461b00608884b80e050826158025280672c66389ea0082620ae461f,
  0x27421427426e0608,
  0x17b67b77b67be0608,
  0xc0e5c2861dac90c2e0e8084a160e,
  0x30218348048558a885200c4bf97c80810800a84a83086508fb5210703800888488201706c0888f92e592b02a81907705580300a3cd023186625,
  0xe1a1443b028d12900ee06701d861d7c2c867359023b2ac801d18744671a14a67ca510940a5102c019c4c08d196a349d98cf35cc058899c7385a8d89522,
  0x866a08d212a860400c4f804010a2058274194c2b8d0128464b1e45c10618858408c0118027318461f,
  0x265952a165990a0708,
  0x85842031424971acccc0631034c49518cc54c4108868b62121051c7bd188a1089133bdca4520,
  0x62b250c174400910066821810da205148466649018cc0289588a3617,
  0xc54474454c4c0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_12 : Infeasible signs 6 parity (traceBox 4 0x4d0abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011010107100001110107700111000007110701177077 0xbcbbbbb4cccccbccb5cbcbcbbccccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0x1c34bacc1628bdd5caf32440730518bcd768a101966af308a2c126500a356ba97
    #[
  0xef9162e39e4d41d0f8960510,
  0x12088500b00c3b0e4230806b8222413021842111863b0221434e0b00c0a0421098449042501c2089e0294e4622,
  0xf00a6423b4ead667015c0781bc06304aa441a4970625050829300c009900ac08e002826dc0296da79884670b1040a017020a0b3e4d539712da6ad2015011928e1895e300b69a9528,
  0x29284781228a460708,
  0x32006804d004ec0278025018a3a9c031028e10d01a4009800750d021884112921400ae50e020d07930b480188261b61004780861392040302f823d4379aa2b104b80d1d1a109625,
  0x4000d194f0576000400ec170c,
  0x4000f154f0974000400ec170c,
  0xbc35008bc42f335c01730bc71f04e0217466062f1a3c02f005c02f69dc4a710bc13800bc45f591d737191eebf10bc077078051f105dc2f585d217791e62f205c68f917de9527,
  0x840a0e1030c0c10d823610d82ac0710,
  0xfaefbcfcef9e0608,
  0x2c01ea00b0142848510de09600160085129c13d4016065808de0a14a21042c1058537804d944202c89960c1623d400de221457a817a54b00854237d06f18b01a6d716169624,
  0x1004c210ef00831c0284800e40c121004c40001408a0c4580108a12800811382200c0a00202610200ca10c208808c010a1040889714e5627,
  0x200024a021403600808,
  0xc4eb50b4ec4c0608,
  0x4058210064346582104a02d01861182014118e401600070030046880108206d800431804154081128e00c1605d0905622
]
    (by decide +kernel) (by decide +kernel)

theorem part_13 : Infeasible signs 6 parity (traceBox 6 0x1682a84d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160000010011010107100001110107700111000007110701177077 0xbcbbbbbccccccbccb5c5cbcbbccccbbbcbcbbcc5bbccc6cbbbcbcbbbbcbb 0x5092f320a3433211c3052bb5e621098664211458248a012caeb
    #[
  0xb600178047023a000c840c8417810a828c92060e0c80200001863e825d027f9022183a004b846e0065824b800c80ab041e161b9013003600110447020a820a8a0cc001808e8c2f081502060e221681980c9e289c1bbea62b,
  0x83a0436083205360808,
  0xc1838d05a801c430d849730a832a4120837a061008cc1198e080c7a4cb805480f005d8018803f801704101aa440b8a08252e088014bc446042e305c609004b062448f4954821704085882f101e9629,
  0x2040270020403700808,
  0x3ee3ec3ee3ee0608,
  0x4010e40b0309b02c0a0200b2a00802831020a9028090080802159008122801296371b,
  0x7a00f40ca214043f4032a30342404328826c04a2186840d026c086a690c05102a2057a0b2cd140e8704861d1425e824310867034c1a96e610f2106860690b0116110a17219c9625,
  0xc0a0158a5050084a202104e1842206604808c431f108212d02d8714428470807060320e282014a28d82cc561f,
  0x40e25038c4260008244e4091180804907b010021600088aac0210084e5128082810270a0c46b1f8409c4525,
  0x8602821d0602142c02820e18062a18310a0c021c480c1c9a2618,
  0x8c06d0808f833b83b202c3802c0008802c122f864b8d43002c0008802c00918a030403003382339ad08168082c0008874e0297120700478c0882f586df32638824842f903a8f18850406030a268203601f124f1c2f9aa62b
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_14 : Infeasible signs 6 parity (traceBox 7 0xaf168aa84d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160000010011070107100001110107700111000007110701177077 0xbcbbbbbccccccbccb5cbcbcbbcccc5bbcbcbbcc5bbccc6cbbbcbcbbbbcbb 0x284c9177b054488d028d3c70d1851aa95af96284975b1b2084c728d1887c523f10a2c30451a0990ab90093d7baed
    #[
  0x4480024001005445a25a1e00dcde0e5f8006404a0087007c00db403c400278351f,
  0x82f008080f20708,
  0x8144a011b1112623020046c4218954640158d904e298a0144ab72480480d3481050ae5385cbe4522,
  0x3f18500f51bbc90f487c01f13140341e9403f1b6865f44a802f58fee9a00fc8548ae845f147d2ca202805f241411f00d16bf4a3c0aa08fc24af8eae6f3852e9524,
  0x99035c2d701686f836f420e287066928d9a4f2a5526d048c015380c00320542032b7967459d1fc423fce862168d9860f56b279b400326cae8a281b29522,
  0x1f06182220af920c426301c007c08940a10a844564254ae079f006f01bc425089160c23e7ed43ab88e0131d295347d8c708c501802b806f647829530c6c9549bea9525,
  0x1c9d4409eca570240005094c2740878e9838d445d018061443b808b100487269016401af8c3a03a1ecd2241853377c0a768f0657108407b81ec1142c9427b197e21439bae9527,
  0x1c620f0603a8071884030c46a007020be8128a920042211292cc07188271112214d40a50912a480129c49800719e8b01ce2f80d868ae701c0ee3a07000e01c04200868b82891a2aa526,
  0x13bebbb3bebbe0608,
  0x1510224600c089200a031c1a67221300cc08b20418c102e7cae3617,
  0x56746108a40e00027da74490011a612100225a382517,
  0xa2145cc2122e0608,
  0x1e00550409044a0418822b8a340a55001b20470a958002868100419218824c9605020500010c080a29020100189cc48856144a0001071704080e3100278e2e8c220a0502470e0100a39d1c8210625e96a628,
  0x3e86b5250611c44e32db9012e2094264887130fa1324ac300712064b878890862b30c872c0606500c72c221903b98947404a01c4d1b98e229c4112d05800d66c3c10600451071983064878a528,
  0x400048e4b410188c000280904d274b3189422431c804b2095ffe3617,
  0x17819414380062129bea013c48a03d6467182969909a8c1171f80a9b068048118d65509b8504007c051025c0e2321409e417164a39f06ae00359043820008b020008090c8a708aaa9529,
  0x1d0d280ef0a6c01500c4803081403930a849b20a006711b400e004137703800156bb412e0226a0a2ad423901b502630044b5045149f004072110cc63c2864c693178e2641c9d3f21ac40528222248031c952e,
  0x2ac04703600b40ad0851288cb690240435394425130684fd008c047691c02c0484047211c25168d4b331944a1a01b14bd0a892b4251421100b204701b0a0839b123e6a4049908f842ce88f2952b,
  0x711a1809f0f888101840e7c0404471401801000408841ac026806458e700281ae3041c711d2460e10408f65bd836500890a521b803388f0033600726620cfa0a20cee9526,
  0xc98c22eea0b2d3402d2d0b5ddc8379a00457c4379a00457ccd9340185384210318457c6379a08de68a70f21a1730510cf628d58302e80098e48379a9b5ddc006f253d40542103038e842e55e49932040a6c09a7f84115f18de69872ae605364235ddb98538429b3090f10414d9f85a5af1529,
  0x26260620361617120808
]
    (by decide +kernel) (by decide +kernel)

theorem part_15 : Infeasible signs 6 parity (traceBox 8 0x6c0af568aa84d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160000010011070107100007110107700111000007110701177077 0xbcbbbbbcccc6cbccb5cbcbcbbccccbbbcbcbbcc5bbccc6cbbbcbcbbbbcbb 0xf9e2eb74995c366cad16bb260b96bb5f5890d525950a9d324448176af1666a55b1abb3c70d33730bada0965725091059ad04722d1896452bb10694322b08ae412230083d46aa5
    #[
  0x82009178008000c25c7a72e131089c1613,
  0x804082004220060222c0444000e0604a229e820002302a1689282c9c351c,
  0x200901808c0002e04020091003092000300400c409856088884009640040825c812049080000f18c008080cb08814c6005659c5625,
  0x1c81d004fe15704bca8392b6643a00cb2c902af200e441c812270e62416065453f2af2fa7084844394414474353092d6107250e54e819d0232cb1cdca520,
  0x50108c1058098640218200ac021301229008816008ec4084104b8090a80524a8069c361f,
  0x40114000400740808,
  0x4c70b9e4c80b5c0708,
  0x81800044508e8220461a98e1080e68002589e61896c001d0005e0738021c947031c461b,
  0x1c65608565d40055e56205d401c80fe3c00c7f69fdc3515,
  0x5c80a886191e21802182540810803204218c108e3a807e06978021a03250e380430408171e8810b01092108e08062996a0023204e3a62194218a21862182a0005c9ca621,
  0x1f81961f41f60608,
  0x6d00580182a400b007000010258a006849811a081007043830c08e15206223aa02608500c130c00b0c092e411c04b05800b011c00d640823020f4010070a2004cb8c0019a762a,
  0x1880814000084ca09029c00520a10124c048000a0cc2615,
  0x82a2482a408a4020540006270a2e2188662cc23990250ca402022000042888231cc461b,
  0x100000000402880080e0002008181801848340856060280203002444c2719,
  0x304203034b0c00316a418210181a5860018b4e1616,
  0x1400030035c226166808e019e437e82d711b22274149129d3d6602f876c949a00f6634451c863905fa00086220b081062906ca7e84682cf26a684b9749620,
  0xe600650dac0024032925b00b60b303048170090800a0a04941e083c2824875a41e0d1ca84c014047027083bfd0048c7a0bc3011c0f08e995cf40610609a49621,
  0x4b04900848002a090605220385c0204d08030b1721104042c0042e3618,
  0xc0c0200184a6730120df29803d8c089120001000a8c58962b35c60162c100984a451d,
  0xa0a1a061212038e0808,
  0x3162ccd90eb0187063708764160e,
  0x814081a041805920808,
  0xcc03182cc001824d0eb45f810a41da27b845a2a10e061a94a88146801c0c9c20c422c650503360c33b445d492821c705800f4018c33ea6c650b07201c29f9a9524,
  0x71340713900a9d505c4e42433a02ad5f8407130389ca26daf82351284071308713828c62025874847f601463101334dc2b7fd120e2600a9d428713482361a62a751c389a3153a823188960e2618389b003899a07130a0e26601c4c087135307130b1622,
  0x40024000401c40808,
  0x1c22211820221c1a0808,
  0x2a220b1e321a121a0808,
  0x10aa42ac09d841011d8276160c,
  0x112944a811d821409d8474160c,
  0x381800038030c06304e08120080e0070000ec22001a0c208818242309c06a0889910018b2461d,
  0xa02213c0586318642425021240484088000670840082190620c21be15ca21920802246488301c561c
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_16 : Infeasible signs 6 parity (traceBox 8 0x6c2af568aa84d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160008010011070107100007110107700111000007110701177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcbcbbcc5bbccc6cbbbcbcbbbbcbb 0x58a1220ad58d8e5763153b6514a9440659aa342026bebb40265
    #[
  0x8a024808a02c60708,
  0x3616161a2626061f092705c6170c,
  0x40135004502c1e8009200248001200209b47a0d9a2712,
  0xd583180d583940708,
  0xd583140d583960708,
  0x108824a10882c60708,
  0x4f2182412c021400b0092570a93830054c80834490c0ac3848644a3618,
  0x18560181941400090000112cc131280804800250141a018a23714,
  0x2042004613862521189080201e0880494b10011c550a11441142188200a4b41084909c1a4568c04ce2240287b204784005c5624,
  0x1322284488c002e0400885317210c01842042008708210620ac0882d144004110712aa0081080690471d,
  0x322012202a180a1f09590990170c,
  0x109044410904c40708
]
    (by decide +kernel) (by decide +kernel)

theorem part_17 : Infeasible signs 6 parity (traceBox 6 0x1322a94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160000010011010107100001110107700711000007110701177077 0xbcbbbbbcc4cccbccb5cbcbcbbccccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0x1c34cccc164be51529243e411b8e5d63146b13142032a56c211118257abdc021b
    #[
  0x4985c214981c60708,
  0x1000dc3f0014005eeee160c,
  0x2210221c222023120808,
  0x10284022008a4889a04a42e9e822a04c60802202e9e2615,
  0x71804b017824b076023802a4025325cf2e255044b30e04253e3447100940974af0438384ac5e2848412346db2e104a8a9b095f2e20e144b38e26252a5da9523,
  0x8a024808a02c60708,
  0x17a179f79d79e0608,
  0x3f03ee3ec3ee0608,
  0x581c0020001400aa61a00a42505884c6a0739a82e2900980ce8000811148901904a6a92b8942e4522,
  0x1c8174e5e7071e0708,
  0x8017013002c36e0980c414ec44e20708d041011829b102802000850f01d0510116014247883004612399600101520a40059ec822c3886cb02bc43028628dce7627,
  0x34291102309468500a519c80000202902d21883210431b0071148251da441d900344a608e8120a0e940fb01c1000e0081a5527,
  0x1531500d90210d90003640820d8f146c8038d90028e6a0a1b1f001b1e11b20441b20146c810c363e021e8495ef1020d8f012a6222f78873640920d8f0087a001458041b20061b1f3145846a1e8423640821b1f050f42021e8477a11ca6c812254c8606c7e443d09b1624,
  0x1e30b6847c007801e10b844d5695e7c083cb380be484d61f026c1134e2e513541e59f1bc40b280ab226c80f1230c8c036803eb3a406c89b260fa93422e4878a9524,
  0x2424612605402614622404c0610
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_18 : Infeasible signs 6 parity (traceBox 8 0x454b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600010011010107100001110107700711000007110701177077 0xbcbbbbbcccccc5ccb5cbcbcbbccccbbbcbcbbc4bbbccc6cbbbcbcbbbbcbb 0x80361
    #[
  0x4060806040609c40808,
  0x2c303560c40bc40708
]
    (by decide +kernel) (by decide +kernel)

theorem part_19 : Infeasible signs 6 parity (traceBox 9 0x25e456b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600010011010107100001110107706711000007110701177077 0xbcbbbbbccccc45ccb5cbcbcbbccccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0xc14d84428b0cbb420200a9da1aeb
    #[
  0x1800640e2535a800458cb6055585ac14500a55e560014c044d254dcee351c,
  0x11e185c1f0068f0c2e01dcd2388a7242e21dc523902f0c2e17e1a0b92ef0d7e011cc6b8150085e04dcc0b8b37288e811cba800d70a3e98bc06bcc961f,
  0x1762661762740608,
  0x880cd003e0011823e002300f080c406e78485865900470408823506a90461845916088261862c024712350b7f9e0896d612de86b2006188590f410073851d009796088cbb00b24c50011d063e34088e3e2ea629,
  0x347919a4478d5a0708,
  0x100088041b09080842900080341a1592059bc246a0061101a4c0048301e361a,
  0x10004080401080616060600190005002501040014060e0094171a
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_20 : Infeasible signs 6 parity (traceBox 12 0x434c81a125f456b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600610011010107100001110107706711000007110701177077 0xbcbbbbbcccccc5ccb5cbcbcbbc6ccbbbcbcbbccbbbc6c64bbbcbcbbbbcbb 0x0
    #[
  0x4985c214981c60708
]
    (by decide +kernel) (by decide +kernel)

theorem part_21 : Infeasible signs 6 parity (traceBox 13 0x2d0436c81a125f456b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600610011010107100001110107706711000067110701177077 0xbcbbbbbcccccc5ccb5c5cbcbbc6ccbbbcbcbbccbbbc6c6cbbbcbcbbbbcbb 0x0
    #[
  0x2000274020003720808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_22 : Infeasible signs 6 parity (traceBox 14 0x1632d1436c81a125f456b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600610011070107100001110107706711000067110701177077 0xbcbbbbbcccccc5ccb5cbcbcb5c6ccbbbcbcbbccbbbc6c6cbbbcbcbbbbcbb 0x2444ad502433ca2ce1a6966127a952c509101cd2d5d8c516c14524f6b2bac40654e99c20256abc40263
    #[
  0x1e15044690080c88e80842019aa008282800068820680ee090026304e12922028063810221000000c47184212f24624,
  0x20205a09544235904044108311a8040c412743612,
  0x1e4080010f816a25975c290c10fa054eb2210fb9632f20c905a010fb8e3fb008dcc900197840dcc4a4a4d06087d3032f211db8871fd78a4c6c0d183a1865e4385be8250ab00e5460b0d3c826360a043e3a74640021f40175a0124f78487dc4821f460cbc8d1623,
  0x3446920996828d449bc406292a228008120488c4331604ce66120ad0c2516a1702481719cae4521,
  0x18310a962a29002ec38a8d584101aec08a805514b5aab00a805502018d7b8a8a5500a8055060c0ab035c02a3200c55ea01a2a2e602ec40a9cec690229522,
  0x8869052000a582800939c11004006805921e4046018120e5088018e19a635030c220a054c584309a561d,
  0x2258894412491894468030335c062300b982c17a189de2340081122fbf896f281428a45a4520,
  0xc030000186608102208647a0727c00609806580e898866081a8130260180441064c82222080d0b2e4620,
  0x28050c77440c397180030492c2010258018037c21366780c83620c36881494987a11c33bc30494a45208726e6520,
  0x2103942000ecab4001e4413418828022aa14f858204e881c251b,
  0x489cf288e90c1d70510ba160c,
  0x7380096e28010852244189c10af311bc168f01200c7279100120284781cc2c30a93d1a451f,
  0x10600809683004c86001684061eae8a829114069aa2049306a0ba261a,
  0x1038057800dd82d8e0a4234822a142d820a4c184088c0621ae40449801858658414e6310ea4d0508c18445b001bc296c25b1014c414e6184a34a21bc470000dc2690c5b34462eb523,
  0x3784e920286914028b3e00f1cc228c5aa5010c4e900040f0507045409bc04729e4c064964215782840c24b11283810d2c6adc6373148ca312f04b79c44a1a0148ca14a9da9527,
  0x22161a2622161b1e0808,
  0x82914c21823942210084211410481382518705202411d220481082508708448131a9009c10471dc561d,
  0x3054e4120486000704c0082658100e120940a14012119804040384c3c3619,
  0x1013a200a086989800880608804088604304a8088098882581c111043581a4618
]
    (by decide +kernel) (by decide +kernel)

theorem part_23 : Infeasible signs 6 parity (traceBox 14 0x163ad1436c81a125f456b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600610011070107700001110107706711000067110701177077 0xbcbbbbbcccccc5ccb5cbcbcbbc6ccbbbcbcbbccbbbc6c6cbbbcbcbbbbcbb 0xc983615cb152ef6b2a145a654e9152a243a80f2bb51a70d3693059999443e490eb055ae4073334b6dd460a6c683c42670caf42026c20176a2d
    #[
  0xd02200e214a702806009821b631c608c32c800400b403805352008170250263042702614408170da11dc00c032a5621,
  0x816040034018010825201002d11630c108a0040118120a11c208fc184b097085a280100e01c929e4048280102a5621,
  0xa135824038406106a190127202009806009a22200a3004e098e40b8200a82e598c00a1604864461f,
  0xa900978283a0835081a800d4d54c20b2281a8e73c711c4282001a8a1a800d460231408801f0c18638b2350b848a4106a0464181186160014028a004cd1a1f0923a686a00590281420d5088e0485aab625,
  0xa5a75e86255c0608,
  0x114218410a3cea42b029168d6988f0019474c21e46e8c0400e0a20f0c454491428c75040000afd28d29084c4702d142263d829a7522,
  0x1b00f000980854f2087270a0c6264315863610ae718831b18ae01ca085434c90ae198819e147d8148446c30800368236490603ec51b063608ae013011042830a4e2ae40889a9625,
  0x22007402000740708,
  0x2c170ea9706c98a39306c59a38704068ea9e1518,
  0x8984c410982c60708,
  0x2ea835e6c4934a0708,
  0x14040980404021e0e6004c49c025604314504148c1eb6c3541c7e351b,
  0x2c88d7097a5200ecc04690824b11b2090a0200c0d2b4487380c488c31b5e2c8cb0013a043aa4e80c4a0241014006041f210032584d5884651d410888580056002450b3ea524,
  0x1444298c44249406c46c04604c46a0e06f344c2c1464426584c20542e2c351d,
  0xd50a4c0620e68618b20c06ab1c8eb411057061310272016466211cbe5100a02b485840cd506204132d00dd283c8070c184d532b007a10c1041283d0720376a9524,
  0x2028018241ad210030d0b08b30488134a5904c000d43085b01282204023413870946c00542028520068328be5523,
  0x40c24098485a96891745e0340144d6c8a2503e044200d43e1c3519,
  0x2742442742740608,
  0x27424a1781720608,
  0x492eaf08a2c238a98e5923ba0610,
  0x2240c768b82b402263640cd4ae48a122247813a2516,
  0x135067606220239ea000bd0ab0402e00b9c6a53102f9e04d0905182ec65042914bd282e762050b85700328a29ac4739c3694c0b8649498a6393414a6aa520,
  0x5640440928195856457118d54650a1a456233820502c210189942b623a477768d486b01ad411b4e0a200970ce37260c651880e350074a5640cac9521,
  0x12b32c12b32a20608,
  0xf402dc021c1d9025104f2094492f0051010e0ec835e8189183410d44140279060200d40659c355ca201b2528841a04d858d565eae6c097a11786140643205099b03289a9624,
  0x38430003eb81d10b86073b4a173803c801f0542087cdd680480f4aa10014897230902012009580fb24600980544806900d23a04524124004f20204140884004e22100020769625
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_24 : Infeasible signs 6 parity (traceBox 11 0xc85a125f456b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600610011010107100001110107706711080007110701177077 0xbcbbbbbcccccc5ccb5cbcbcbbc6ccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0x1c34bacc1663650924f20aec73235aed2c60a5ae2032ed08c8c10057aae5a5ac7
    #[
  0x44d60022e00266cb0d8c7e0934600143098a8e004581a38b034207570325b3105f7224c2dceac8c8037111c92d871085044796882c0d3609500892d400cd9242fb904581a219b2c0125a920b030066ca338e7810cd900125a04581a41d5e8203ab80a8e0bd51c0291700e1085111626,
  0xb18c058c70416310c9b5a0214a8063df80a67530ddf000b18c72c630058c60858c60963186214a041631002c6268b18c84dae1c6ef8082c62a4ae800163180c7bf009b5a6214a85214a0258c610852892410c1429500d2d804b18c110a52f48218042940136b8018f7d52c631d1626,
  0x8c829a82820a0612821a8e029a921bd2820a061602a608a83a2619,
  0x13202982202174238642820915d42f028fc213410810a083060945006342ae9b1e72e88630a9824512572745a2003121d004c109dac103cda42fa4800201d006a210ae9526,
  0x38402208cc6440889b030110703608828a1bc81a075680be0888079219c0cf6c98856488b844408a37d199dcad24548224ab4cf2088a4445a2a29521,
  0x6003d268046428474a38081a0610,
  0x3006ce3046a48002ce88033a0610,
  0x220e1a2e220e1b1e0808,
  0x1a081a2e221423100808,
  0x3470dae440119a0708,
  0x4004508426a064009660a05250044028a630000609c4180107098a8990649e0250a2461b,
  0x798008011a504610481805d4588106071c0c0834a10a104aa1669400c038b208301444c30c019c608301a79803cc6a4714c290204a184503030c2888dce18408d24407cab620,
  0x34c05f0c18b33018941f13d850c0ac8c1910a4ccc0eb08020065559329801f01980596865a1f4ab012c2b318053a2626f0158019327ca7f1bbc87f5817819687e29525,
  0x86fe041f94600f68001a160c,
  0x88e052bb0ce60910890018400b087045c019c2be6a100056c24622081422d85dc2e6104022d105887309cc4391816549182d6950c6c80b02f802d8211c7309cecdb2a844a1753da9529
]
    (by decide +kernel) (by decide +kernel)

theorem part_25 : Infeasible signs 6 parity (traceBox 10 0x1a1a5f456b7132aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600610011010107108001110107706711000007110701177077 0xbcbbbbbcccccc5ccb5cbcbcbbccccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0x404cfc02a5
    #[
  0x82020c08c849a085020808184b40710,
  0x95849a09584900708,
  0x8227208824422311b242228344e05051090a05822080a43220200a410f8241a361c
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_26 : Infeasible signs 6 parity (traceBox 8 0x4bcb7532aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600070011010107100001110107700711000007110701177077 0xbcbbbbbccccc4bccb5cbcbcbbccccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0xa133054889a5b3f4079a99c34d2d9f982cc4d53aef00964a2eb248ac81d51c3052b510195aaa708a2c128d6b2012caf3
    #[
  0x3ee3e0bcebcc0608,
  0x7e07bd7a179c0608,
  0x121e2a1e121e2b120808,
  0xc0c46d41186d4851060642631261450270694480641918663494030440a70e30c7066100c27071a65009069486067140ee2dc7522,
  0x440a50480016e044c34000920e941a4847707819022196c16e04920100120105220240c920adc37707370cda98904401ca411b8196ca24ae2424221844512269622,
  0xee83680cc83740708,
  0x222064240685006028060980641006010b2a4286642060980061076649ba4618,
  0x3ee3dcbcebce0608,
  0x8984c410982c60708,
  0x10182d808984c40708,
  0xc6844406540642104e405ec6024e10ae52068106a506a69f060a5ca406001c351f,
  0x3208de0e9c6153161242085414e18558c848b0a2c021446f0ce102c605434ea8552f506f449b2ac9a9b19080584108242be4402c41636420bd6e9521,
  0x4008800980a2320050a80190c201a0005004c87001e85a60024889c261c,
  0x4004050685144a104e08140b0689100a920e1a4086640620441e802c1c4826351f,
  0x23262b1d2241f9018a7889022660c9b052346891c2517,
  0x48840a6ae08e5102ee37222e0610,
  0x68a5a754d240608,
  0x198079093615b0381857d24ac333c82b0e2200ac12b4b110b6c0e0625f48110af2244438403081279022a12b404524100066126d02b04563de53088467a69621,
  0xd1848b0e247c84e0a002260011320983801c1615,
  0x5c7875e5e7871e0708,
  0x5c5178e5c2178a0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_27 : Infeasible signs 6 parity (traceBox 10 0x1293204beb7532aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600670011010107100001110107700711000007110701177077 0xbcbbbbbccccccbccb54bcbcbbccccbbbcbcbbccbbbc6c6cbbbcbcbbbbcbb 0x80297
    #[
  0x1028103128000005b0281031280000058008284022844008284022844261c,
  0x1401404c01401404c07c07c0610
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_28 : Infeasible signs 6 parity (traceBox 11 0xae929b204beb7532aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600670011610107100001110107700711000007110701177077 0xbcbbbbbccccccbccb5cbcbcbbccccb5bcbcbbccbbbc6c6cbbbcbcbbbbcbb 0x2c54a153b334c91a1a240a94f369386952af130597ba452899d9f9220d2c735318bb452431019998457abbc12b95d60111b41
    #[
  0x1b3023881c6277a82388284003888711012884b869718e3049700128038a697065e064b8c5e0c840a129941852e824b82259ed0045e1025884b8838828402841caa0212805e027152aa1aa625,
  0x82f008080f20708,
  0x42002e3e01d11980862c00307800421f2e1615,
  0x120000a011623880219880382c61480202a24282e03802a13882580a0a8a860402118a6461c,
  0xc09002209043000a808a4000e21000e388c2000222382228000311208c02c6b0f118810099a83c9c0481a4622,
  0x30082200822190431148611161481a125051388c110161781a13ac871102310f0350043338010c042b0c80605a5524,
  0x1850214031c8e92800213859084020a9eb585a6aa021b020682ee261a,
  0x28050020c812149048210010604828142100700030c22825140000720e45c60b923840388588b082300a08421ee5621,
  0x102854524311084428832849327c00944e615188cc7041281e05b2805a2361a,
  0x277e000e5b0c30498264b5324380bab1702649043043886046b5e81370d1039713013202992f502648c132518992ce5af300f8e8017ee0072e0c562a24569425af3014581a264b18ac502562aaad7a002fde3204fceac55117ef44d2a1525194c562a78bf7925af331f1d8d1527,
  0x8c049b046d1074306800d045d290a12150021414804470dc05289b2285a832121f8835093a514a6038c351364233821f903a282400f48178055993a203c00a343a006e45a426c208070fa707eea529,
  0x914083310441146039b2021c862886110584402c50148b09a004854409503118cc082832808630665520,
  0x68057e09d1e4a0a54020433da9521acc183d95874092923914040203210039a01c66304ac44a0a7504a22346bf5840084333e263004029d13c4618d0c447449f1a9525,
  0x580083204448c73882482180020c004028c738c131a38070880362148110223841a5008493860041382200d280511a5622,
  0x11302058119821e128692181c1e249f08430486821e020c020c02249805800c0a3082490a05801204248a430855900584b784b10224a012060c20308636883d101200868630ce67a4a624,
  0x23c1340816840c9d5f009a31d0a19a80c0866010045a80813018106426780a81220020402d141930cf42a0026d85a1340119c0d00474884de101819889b78198169aa523,
  0x1f000fc02f06c02af8d0060f283e2ef00bdcef003daaf10fc20f20bc4bf393d83f6d0056009fd64f027c6af11be24f08fc07f887cb1f18fd80f53bf49522,
  0x20813c2110040cb8a8509b8168e7b30190a0620ccc19a9457018516843a00190066033c4a9040c586603a4c06540c32d864a804d8426006604746130c4df04c5135aa523,
  0x27217627a1720608,
  0x8702d808502d60708,
  0x7941150c540a16170ca1039841650b585c51104b806dd62d10b481619cc85c0173eb8050c28a02e242d72e0ee609720e602e022d097382d00b729521,
  0x3d6042015e00bc00e2592c52580120c7090e022f191b0870071871286251c2418e05128c250096b46c1d0028401c49095425825e04960048412956701080cb8125ee9623,
  0xbc4bd8bc4bce0608
]
    (by decide +kernel) (by decide +kernel)

theorem part_29 : Infeasible signs 6 parity (traceBox 11 0xaed29b204beb7532aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600670011610107100001710107700711000007110701177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcbcbbccbbbc6c6cbbbcbcbbbbcbb 0x386cda5a2a564c1b0ae5debcd62a516a3542434c91b4a240cccf24352a70d29743e615e964ceb34a2d12488c80e61e31638a4822131aed0c1178824569640197
    #[
  0x85041002120014bac6aa8880000002220024022a023202322618,
  0x8984d410182d60708,
  0x1ce082001b0a0c7894608183101438e121050e3e1617,
  0x1186590036201ebc18030670e71c18493e1516,
  0xc4826003820a14505121506aa190808904490c1418903090e42083a4a6c0461a4d0092096044c002418484c0c00e88551c143e24530272935cc4d1903e84d70449290850a969625,
  0x2029c30030b0004009161e08001265c7262e1616,
  0x2c215acb1c049008ae0a2c456854b00e638e420c0a2f107231182598200005a0d6c22b8c63014c32b113b861744ce11dc00d02db05488b5d1560ae135b612b24252e9623,
  0xc8816484de82160a428a428af50842846f022c0ade98f5106f04c8806f0364826f2242a62c06f51e6f044282c881a7822c226f1a5913381c1600590191f8a61f,
  0x12403d81108162301e009055280210d6c0000948014018cc32bc64e84df00e60a2410a006f14d0127403c3c3c3cc613f82ce1a0f102604fd346829d242828342b4f89623,
  0x4a451a092465858742fc287428508b1a8584a44fc083863b6a14e490a8daa319616580074329142c2b28a146589a8e14613b423b09d9e6758ed21d0b01a9523,
  0x2000274020003720808,
  0x1ac098640d4008826a15aa0b9c011a48e0c8c69f011a822305ce2a8051a84d5006a00d471188231c6a49a8b618552058600d466a88350564988c9471c6a12ec0c748355c9624,
  0xe42e410d102002421a10910b807162e12a35e805c024e090420c2401a49c01a101017211204e013131269c2579c4818412f0496e7620,
  0x4aa8480120e2004260006004208002b170e2009529e2616,
  0x5344a19a2c0d702004e1b35d8b6133101554dc2ab122c45579006ec5bb0a2a090162a005409619adaec1aae86b015402a15b42558b062405a00e9521,
  0x24a0884474201908426302804c2a710a12416683e8882a221002403301b054aa9a20a2361f,
  0x2042a400281c1490008008a264012a800674848809e0021c223616,
  0x1da26e022700075836001c611cc3749640308c0d8472016002b42422028189c71c801a9447487e52ca88b013009dab4b4e35d43f70261864422042b400e711e83408c401286008ca526,
  0x7b42e596070b0814ac17e001800201458610963234f213f02b984100420625c1450e1805e021a48061f1e000e0bf017580eb046c181d827ba0ca81810606080e9622,
  0x10905228826040c967b886ac0108210803f84731680049982660099840820218a150610802620080208140c8015001d803b8026003bb273082614150095800c802e806f02194a1922a624,
  0x81d8e456591da2c241431024020a2dbb04413118406148060041a5138be361b,
  0x1c490000559da0784261080251862d00256888a54480009a57896519d63283a808524015c551d,
  0x2d45356180265206c67021a8c353d3c8b630389771a6962ec87888d036877657a09187024a36106d42a3a1061e11550f1121c49698e120400b108e0b09e9523,
  0x1267d5ce2148610192880c160c,
  0x4829800000518670610160003126128130410aa608e084054225ce12425263246488101e561a,
  0x2512640992880301a209647e06180ca50f041120800454709a031c04668f044821803219924315100121b40811030212086c048c7620,
  0x27424a1781720608,
  0x10e174d85c008c05c13d422a7a28038428c0c72034651252c50700e0226d55bb64122832013aca3111a9c31620126a41b840610b4c1f5b0d2141828c3121d589524,
  0xc080528228409c19254ab403849520800d26c48d6140986ec4c521f48846840c2796c8470467424880268ca44880782f04a462f218c1a27525
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_30 : Infeasible signs 6 parity (traceBox 9 0x3214beb7532aa94d2abd8e2d4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111160600670011010107100001110107700711080007110701177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0x1c34d84c3232c51899257a4168b751c31468a10c6c32d1089641005e6c8db0aef
    #[
  0x212302045d902bc2100a0468f108c617240a8971a2517,
  0x1bc14dc016085836c8010812c034e0858021407a80150cde405416f0285305841bcd2c02c81484090a585a37a05901b78359021524580909564221514b078b016f1a9623,
  0x4f07180c80644732060a1c3ca115002e1612,
  0x101380400604c1b02010000c0881202600c0180200c04c09805024040088100802c4150120460dc9200100c1c632855904723,
  0x1cf84fc40048006c1803020a001a23c2600c606e7c14420828042c88244c0ba08648048824f5a174091421078a8c0225c80602841102242218296e20288a308117c08120028b2234103a0059143022b625,
  0x11cd404a2c004d4f80249e8c1046084118434e5808235021869074e580b2dc83082308d3960410441aab94155728271ee0430d209c7b80082340927b5c41182208d01186990927b1482340841182104636104618e3dc2041183082312104604a2c00acc22228b02f1624,
  0x1e120e141c007403c9c880c3a0038a6a01210a60003873c825a05a8329c179844b08f2a4c0625824b06220314225804b0096116901e02c50910225c02d14f3016c012c144260e049728380259c9629,
  0x1cb460e5c101cb800813e1872e042b15081cb830397058562809df8856e350447cc1072e0319218a3243136c062562a84204f8a3971389df82072e034b65020e5b00813e09cb8c0562a828f9c0072e23872e020e5c0a886d04c90c008f99035da82158a05cb8e00396c01cb88496ca102b14588f99011f34d162a,
  0x18a02a406518548821011170a10038a0093815928c512a40610045182518293982096518410027282938a20a431048302939c208051849383278e728c310293809380a40841a041a241caa625,
  0x10049e02148c21020391230270041484c380039c038853025712532e7886530257025700080a25124684149618862100100253026c340802788c25022d800380a61a250e038053025b68a625,
  0x4901a004901c00708,
  0x900d29a61e80900a69a619a0610,
  0x1604de0cde01600429b640484096014d86f5042a59601379c2c085802c842102152d6401600378ade005803d4d7a86b2048489bc1211c5802422a6c216494e0459290819b9a9625,
  0xb5037c02881ec023f1014190c8b9066d024c09c4212880a20da04101308221047e6a78905105602643848121883f05e248e02389c0e044a83b8705020a11627038860141d94960200009189628,
  0x118519024740009200819064320204a020720000916420000790e421903717
]
    (by decide +kernel) (by decide +kernel)

theorem part_31 : Infeasible signs 6 parity (traceBox 6 0x1752a8624bd98ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011010107100001110107100111000807110701177077 0x5cbbbb5ccccccbccb5cbcbcbbccccbbbcbcbbcc5bbcccccbbb6bcbbbbcbb 0xd9a24364c121ae58a95eb415098d4bb5f4cae522265693d01e642914e2653488cc166bea34a2a524b4480e18295a8855ee05b38644611278254e018fadd
    #[
  0x1db87aa1db872e0708,
  0x32893400242cc148ecd0440248400020204ce9cc40646ea06740486304048826e3521,
  0xc080160a4eac114192242ebc0610,
  0x6c138e4802007ccb4258248610020f0104a69064823447c24966c690e348c869042287cb38c352346498b6a34248448aa62c981247523,
  0xd0023208d930239a901223438340e43018ac8a0301c984e2a138ac06851e0807c451d,
  0x153ac4504a93c0608,
  0x17500c47d9080042f85fc00c2cca0454c6506594142008686ae00c8acf3874841c054804c5cabc7747dde90668aac485040478a0d1386cb00cef087247528,
  0x13bebbb3bebbe0608,
  0x41e302c0543c29048c42332a0610,
  0x162416320630072e0808,
  0x141c2424141c25160808,
  0x2e86cc2e86e20608,
  0x34e7034e71e103bc18340510,
  0x939a1480b120a8c201322a40461029950aa363231022731304c4623c18dc894301918af172a04ee4523,
  0x12b52c2ad0abe0608,
  0x40d6464007544ac2db88c8ce4a432a0198420945428444dc609e001338cf2e351f,
  0xa028188844057209020b439b4c00200908ce8610088c211200852f020e21004820891d2e4520,
  0x44380c01d8672021844400b282e880bc1612,
  0x2a12621806c04820611a0780610,
  0x2c90bb20cc03ae0708,
  0x80c1007060907101400980e801a8e8ca40c000c8e1a000eb81050261b,
  0x904466300804f4836880485129a894c003900112633341854404109144001718908211aa1dee4522,
  0x666f8c147c585f9826d434d2cd44ae23700da406d4308bf3422224185f98106eb4b5c744258e392c7961eba498c1401112011128a0369581b4da28f9068ff165c302111282ae23305f9850016001b4c670ad32c638e1b501970c0e147c08ccdc699a7b85f982147c40a3e5d1527,
  0x3f03b03f03e80608,
  0x12800420ca442444e028a48180402422a8884027c42a008128e8432ae351c,
  0x2b4e1123c12c837206102877811a001444383262516,
  0x9880a211041c6090e50207181001108053963e1616,
  0x8281832042c15160808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_32 : Infeasible signs 6 parity (traceBox 6 0x175aa8624bd98ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111700000010011010107100001110107100111000807110701177077 0x5cbbbbbccccccbccb5cbcbcbbccccbbbcbcbbcc5bbcccccbbb6bcbbbbcbb 0x8902593c70d186d2994b142441b38e5ae3146aaf682aec50856aa2dac864821152824ce0168b3f
    #[
  0x162416320630072e0808,
  0x1c006051c3472200308321c2c70c68333ae1614,
  0x10891eb192e65e88bd2766125cb68064b8108512e14b881289c63af4438927109eb292e625c84b98972a1024b824bb84b425c41c44e321081178d25c0d01c97a178c25e4a524,
  0xed0ec4eb0ebe0608,
  0x17101306134200c450201464055012344449534a4970a504858835c2d90961c99ca6909308d24a104a9885110dd2018811b26524,
  0x31c40642289c4a2421888460b3091cce4017184422206226945401a04427944051802440990644522,
  0x3b00640834080223c11e1034334223c04700aa22358e04063bcc60d2c78655099049d0c096ba3872ccf0870e9d04ec4ba10544385870e5c808ce9d4c42958220349525,
  0x510446001ba4068087880e408f468c44cc68080e80444658008f260ac039be351f,
  0x44250187c1884307842300ad00ba402021609952010208dcdc801e10de316128c003e3242022462120150822630d6119d4560ba08a44018c2720061021230884690342118c2371f700a87022ca529,
  0xe800e028b0e008a140e041028840c10a8028a10900f209080f8261a,
  0x1000ec0041a2194411b405a08e1000e013524024e988864108001020144105109002080838282406c5520,
  0xed4ec0eb4ebc0608,
  0x8d029a10c04ac0708,
  0x87a94340b5240608,
  0x1cc07aa1cd07680708,
  0x5b0a0c3993a8a589162c49d3c160e,
  0x18e6f66bac1659b59aebe150e,
  0x36e46a56e26e0608
]
    (by decide +kernel) (by decide +kernel)

theorem part_33 : Infeasible signs 6 parity (traceBox 5 0x2a9624bd98ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011010107100001110107100711000807110701177077 0x5cbbbbbccccccbccb5cbcbcbbccccbbbcbcbbccbbbcccccbbb6bcbbbbcbb 0x182c5179b532499c82591c30530f6ce21318644611208254aabc02d1
    #[
  0x162016320634072c0808,
  0x412085a041209340808,
  0xed0ec4eb0ebe0608,
  0xc0222040a4021204120153d1884002002d8cc6279008c0140171b4c46bc043a361c,
  0x1018212109821a2069624186988c0710,
  0x378c4e024e020b0221410b9237809c000b2a6f406f440b1aa750df0059180b00162c0b0464402c94160242c09c0c4e02161616022c846f6c3796216ec8ca2172b520,
  0x2003140104820804100c44bd12d581ec1840620cc2090a30522449d41002d34628031146204623a90f0804d5b56903d81080a1000e572901394441808378c401890a4104120412cd7ea527,
  0x1e407923c300301c0801c20618001e809f81614,
  0xb163658d3a901871b6c69d2e160e,
  0xd200000e1a4090c3c0190c1a30724595802c1615,
  0x1406300408087033444630080ad807358180249a3510442712b8cc0d324600ce830082f42042abb0644524,
  0x1004204029008509c08220f0190012866aa60804760218100990808ae3619,
  0x4036000071402607004a00801299daf81612
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_34 : Infeasible signs 6 parity (traceBox 5 0x2b8626bd98ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011010107100001110107100111000807118701177077 0x5cbbbbbccccccbccb5cbcbcbbccccbb5cbcbbccbbbcccccbbbcbcbbbbcbb 0x101cbbc60a5dec7c40656abb4228b04018da61
    #[
  0x8040102018100a0000402000680414000001010080481012000603810104c0b07a1416116082c1a2723,
  0x2060a020a0602040a06020a02060b820810,
  0x5803b062433c11d8c20046c031303102a003007909e422a301843e08a82061aa345c21e52130c8966c284d396080803b08f815031e48e0388ca7908a822a026807930f842ae9896735aad6583188c952d,
  0x59c3863905aa5a43863a85ca0610,
  0x5d65a038639a3863945f658c0610,
  0xc82dac82eab8b38b8b0c0510,
  0xa8adca8aeab92bab928e0510,
  0x12100465e30382840f41b161a160e,
  0x65458611471689478c20a9443bc52458c1516
]
    (by decide +kernel) (by decide +kernel)

theorem part_35 : Infeasible signs 6 parity (traceBox 5 0x2b9626bd98ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010011010107100001170107100111000807118701177077 0x5cbbbbbccccccbccb5cbcbcbbccccbbbcbcbbccbbbcccccbbbcbcbbbbcbb 0x3464c166b375cb456241088dd5284caa5b2a4486891ba048278e1a3030b36528c7c92f165abbc828d1c3050852ed94322d686ad422376560945b916d20168abb
    #[
  0x1400a80004012c0808,
  0x96400038d80c2a0461004e20800944f22c0186c62793652c0088109a3619,
  0x2004802004005003805000c0610,
  0xcd039a0cc03ae0708,
  0x1c4221028905c0831700c667100b1cc000400086663aa814726388acc0bc05c808864239881e4522,
  0x116cc8501b28f088004bd04d48c804100883e2612,
  0x10c049a08d02ae0708,
  0x10a0c8a28b02ae0708,
  0x10d049410d04b40708,
  0xc8318c833aa4b2aacb0c0510,
  0x10ab8c24daca60608,
  0x240281548441c829c71c24e04801248e848c7c8910a33946b5a0243c04784008a02cc0b812262150144408831803981928431a6525,
  0x887245071a981071b0e41194a88ca0e1612,
  0x141d4429689240608,
  0xe8131a4e9031c0708,
  0x500a8001003800100a800500240710,
  0x5968b05968c48965a089658e0610,
  0x2d30ba22c20b620708,
  0x388a6ca083b2c8e10c10ecae0610,
  0x581d045720542d821e0140b605458a580216064151a,
  0x5815a058069405428052b62250152454a58158c151a,
  0x144b54283a93c0608,
  0xb8ad8b8aecb8af8b8ace0510,
  0x140030000401680808,
  0x200325a05aa5a45b805000c0610,
  0x5a059a0500400200505a458c0610,
  0x500180500400200680200240610
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_36 : Infeasible signs 6 parity (traceBox 6 0x15e2f2624bdd8ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701111100000010011010107100001110107100111000807110701177077 0xbc5bbbbccccccbccb5cbcbcbbcccc5bbcbcbbccbbbcccccbbb6bcbbbbcbb 0x1e2c70d2b530965acb652c509101cb5da7b431897c52631090432376b2bc4228d04b440195
    #[
  0xcb12d2063804783af2ce50d21600c8e83ae1518,
  0x4320830182215260808,
  0xf18428138c3000092096a21cc0089a30ad00acd02ab8a82288300505004840006811c63218e03180340004a5be5525,
  0x520e903ce424b002c89c2e160e,
  0xeb0ec4ed0eae0608,
  0x460204a4414a2886c21042410460088e401c0050a948064510b602064590ee480470a2e461d,
  0x302109efbca188d2efac0510,
  0x80116ca280e1186a4106221904518622800b41870010424208a019621a22839a823a2e461c,
  0x68a601410906440098a08052118600201a404400551a06072a991ae3619,
  0x1ec00122f5001c4809a2e2e0610,
  0x1242b52a4332c0608,
  0x3b23863923f03b23863923e80610,
  0xac32b12c2abe0608,
  0xc5000ec406480a0644060020f04ae660484c0e0a0f08d44062697e351b,
  0x4bc48449020d8cc0786bc062a25030440683b092c064012a008973b702e451a,
  0x108250881c505ae1420f183050d08285252c1614
]
    (by decide +kernel) (by decide +kernel)

theorem part_37 : Infeasible signs 6 parity (traceBox 6 0x15eaf2624bdd8ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701111100000010011010107100007110107100111000807110701177077 0xbc5bbbbccccccbccb5cbcbcbbccccbbbcbcbbccbbbcccccbbb6bcbbbbcbb 0x91134140c7cf2ed38b34d22120904c2432c51669255e41208e5da311f8a51a2111864421163af10499c022b
    #[
  0x6c50baa2c41b860708,
  0x1c107b21d407860708,
  0x13bebccbbf3ae0608,
  0x200140000058045855804585d00710,
  0x4c193a24c193960708,
  0x204a0932114951a026110ba40837ae544c020462c7befe251a,
  0xb52a4523332c0608,
  0x14447ce4014ca0681e481499640574b060c880c144ecc984180c69c9d388eee351f,
  0xeb0ec4ed0eae0608,
  0x30942215ce30206551425229e11240a2226e55d4058247414493941900cc960cc372c4118e0548645520,
  0x2c221a4d12400311400058200038000993100520450000c625accae361a,
  0xec08f19ac7b0385ca77105c42328bc67704dd67700eca8300ec91f438e6170cade0b1a0d43b129ca770b8dc0b2a6cf5c5da043b5e32c17685c0ef182e49523,
  0xb43233342a3e0608,
  0x9dc5e49dc5da0608,
  0x1b701cc022302d4b8011014f20b46fe31706c408b4cfe10582a102b5639002cc5049cd61658b402d3d0c0f29228a0b10b42b834e10161ae0d20182c4443c838164059c9526,
  0x20e2016007940ca2028c09c0b0030ed54450d489c220279054479078ac0668c68020668c8d2440c268d00ced749f8c3e7520,
  0xac32b32c2abe0608,
  0x8020840484068e1688bc1410040e852610261298e82615,
  0xeb4ec0ed4eac0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_38 : Infeasible signs 6 parity (traceBox 5 0x2f3624bdd8ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x707111100000010011010107100001110107100111000807110701177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcbcbbccbbbcccccbbb6bcbbbbcbb 0x3464c1b0ae58da532b5954a132abd4cb4522414480f3653897cd22d6ea61229649e509365666412c8e45631768a10d9432d157a10134b51600f6abb
    #[
  0x54b43b54a42e0608,
  0x1230cce1b3c0a608f90c286b9011488291922014831f0c3e157620a4014802900f8299c2148429274042ec8721f2301f268a4e5d8a672c280948414861409f302446722e9624,
  0xc2cb00945440c296c0480a0089430a56401100a0d448c1798a5682484d14ccab6e3521,
  0x400a8001401240808,
  0x10049c300014014eeae160c,
  0x2071a08202092828404301054230505182891d2c1617,
  0x10520c2c0c1211240808,
  0x6c50baa2c41b860708,
  0x1ea87301ea872e0708,
  0xc3980c18080708c0508442194090084198841000240164050ca30c44015ea12ae461a,
  0x51c8e40e706c1d8f463199548625209d0c61965bc0840920052263b0a1cca0745a1a702311c84224523,
  0x40a10a23830e5a0708,
  0x170428211cf4e2ca8307ae160c,
  0x1a4981a5a4881c0708,
  0x1b0ba2b32b21e0608,
  0xe08c0163c0402000eb3144a10289c0604ae2612,
  0x8e08a880c14ba5100c10c081c61c3c343081c2515,
  0x76873b62d60e0608,
  0xeb0ec4ed0eae0608,
  0x40030001401600808,
  0x38f95460ab9a51d518284398808c6e1514,
  0x12000040031af0a0014003b68170c,
  0x3080c8a2890aa60708,
  0x105b142c2ad340608,
  0x41010048203a08969e010161818422951c270f,
  0x24cc0640b000705080606121c8884484a140e8004c8018086040046dc1249b82e3521,
  0x1cc87ac1cc87680708
]
    (by decide +kernel) (by decide +kernel)

theorem part_39 : Infeasible signs 6 parity (traceBox 4 0x626bdd8ead4 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701111100000010011010107100001110107100111000807118701177077 0xbcbbbbbccccccbccb5cbcbcbbccccbbbcbcbbccbbbcccccbbbcbcbbbbcbb 0x2842370c119baef040177a69
    #[
  0x420e005000a0839e2000500142460a0a33212341616,
  0x40e422060028004002800b2058552143062a1c1616,
  0x143d4429489340608,
  0x2006802004005001805001c0610,
  0x500380500400200480200340610,
  0x86c84351951c0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_40 : Infeasible signs 6 parity (traceBox 5 0x2b86c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001110107100111000007110701177077 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbb5cbcbbccbbbcccccb5bcbcbbbbcbb 0x3464c18dae58a982b6763acfd42648a98d22a54480f1c64669779843e591fa956cabcca126464070c54ac14532310a2c32130883daf8200c7531af7
    #[
  0xac017f009d03e100f70d340070042c0e6100f7043b0a7002252a1d02e10e590e5902590c871c680e59120e0cb4048e045902a500f7004a00680887000e0ac31625000e020e001d027f0e4a9a9726,
  0x1038a0c0838c1a1ca07321cb079c0710,
  0x84c0434e801e804441420540462e0e022a4e218442c8805692c2c0c532708aac4e3521,
  0xbbf3c2bbf3aa0608,
  0x609e402f02cc01e0420212059c24e259c01a123974c18183a620f029128200cf2218c023818e1b40e4811081882751bde791c2029a00002d5d400415002014c32ce615688fa060a21a952a,
  0x4105e414101e60708,
  0x3304060a70071015106c2047868e98410938000c38708800c0809203488e2f2c7c390c21e00304146116473d0c6728701b680848008021c718081c047b0100110c1840c014816681252e8e9628,
  0x70105042e0700b6050501062e0106a61710,
  0xce03b60cd03ac0708,
  0x100080c983b600100000c983b60710,
  0xc303260c003aa0c103260c203a20710,
  0xcd83ba0cd83aa0708,
  0x8008308000206160e0e282608128e26000002008006042c521a3e261b,
  0x4001f204101e80708,
  0x1588496831781ae82558415102a84400496822a878382c1826b83589a400a55942a84400e2a8c15021534151a6b808100c180968040008101ae82810758841528400281022ace151a153ea625,
  0xa08032a02040aa20808,
  0x10200c46050500430030198824c80b844486488144e301893983e310580484028488446230b2c50b3012ac364527,
  0x5001b205101b00708,
  0x160000004102a0080300a00628c339800001342082214c00c22260202702048000800c0058071c018820920054084301a1400704803c5627,
  0x101090e103151a14c095c1c2878e0710,
  0xc1880000e0041d04918a00c2080100a000018083ea0040085100604430a630020940a00300400c3086116811c000759a4723,
  0x1130612033800928049051308800624883686248ab7809282dc00b7814abe6e14248c494d3805b880a502800125804900c98c368c36929282dc0824c049204918249e248ea622,
  0xcd03b60ce03aa0708,
  0x80134000000ac0808,
  0x41a06804020b020c8721a19820043800169207884820020a01025720a08024e0f83c2e361f,
  0x1000e2c200040030b900ce03aa0710,
  0x10d04b810d04b00708
]
    (by decide +kernel) (by decide +kernel)

theorem part_41 : Infeasible signs 6 parity (traceBox 6 0x1092b96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001170107100111000007110701177077 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbbbcbcbbccbbbcccccb5b4bcbbbbcbb 0x802f3
    #[
  0xbbf3c0bbf3ac0608,
  0x13bebc13bebbc0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_42 : Infeasible signs 6 parity (traceBox 7 0xa2909ab96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001170107100111000007116701177077 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbbbcbcbbccbbbcccccb5bcbcb5bbcbb 0xe18af4029514b444065a2116382496014aaf7
    #[
  0xa1602160a1603960808,
  0xc340c300c2c0d1e0808,
  0x2160a120a1603960808,
  0x11c05f047c45f105c6bf111c11f38bc01710bc02f06002a7091c2173c1c62f6cdc2ef005c0ef211c847a8bc42f30bf247291c2ef28bd25f0c7d6a72e61a5f597e617985ce9527,
  0x6c81084854e485619fa58e1215012158412150090a81336f0b1bb4236400848540485634f1e823f4b19b2054242a0169ac63640498dd821b1fa890aae758c08fd2de7e967090a80fd2e0da6c38242a05a6c037bc51890a8e6c8178242822d35a84854f1524,
  0xab004500fc1e48002802b086408942668418241800c833f02710030031c96a06b1203021f8012803800300108119002b142401d0fab02250fe248ed14582a42dba2c25b620a182c56284a5589e9629,
  0x10b005043c2c80a4802130666c03882022e83000214502d1c444800ef43b6351e,
  0x344002c11820228000e6080c10b402d6000180345001602164103e20a00040040b0107259680c80820b26018411b2ca09e94014c600053c029c014d29019072819801cc10da10390c090a01506f00ca72c971eb627
]
    (by decide +kernel) (by decide +kernel)

theorem part_43 : Infeasible signs 6 parity (traceBox 8 0x46ca2d09ab96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001170107100111000007116701777077 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbbb4bcbbccbbbcccccb5bcbcbbbbcbb 0x1820252ac1402a5
    #[
  0x411022391a0c45a26130d8c2331c98848a713ac2611160b9ca03284c400a46404436451e,
  0x4048020481474604c482464e06c6c60488504460160416383e144c007c38351e,
  0x56904d813804be3680ca494221820a38468a994961143088c0850be1a6f804105f04447820f2286221422282052f80110149502121e7aa51d,
  0x8260406082605840808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_44 : Infeasible signs 6 parity (traceBox 10 0x1822ae46ea2d09ab96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001176107100111000007116701777077 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbbbcbcb5ccbbbcccccb5bcbcbbbb6bb 0x3464c8582e58a94265eed6d87a44cad65128d40af4f22d3887da09a4bec8cc166b2513a924be4073751898c528d5e220328d08ad412f30091575b4b
    #[
  0xd8192a011d0538400a2306c08bda643c021e09b2158980b08110e00a21dc00c144421e094515a49e06831b01a03286c1a1b0606a1851200d0421c50d8288788513806830a20051080d26b623,
  0x20c026a0208035a0808,
  0xa8348a043484a864caacc040200203694b86140110382182d44d02200848dde88025cd2018a41251419826434e34a56c7c47002f47523,
  0x8584d410582b60708,
  0x704000844846004484500020a0384252220a000c70005014788418e658058010a603814884130561c,
  0x81b00028100013004241020060328a041601428200c4061a29802f0106c001f0110034361f,
  0x4140f01100c110841906c1100819060390645d0e009008a30e01229001004420e460148218e371e,
  0x6060048540ad35c26c8180788f00849c0060704c0e6021215031bb610181800c0e215da1000c0c481818006068e788f2fa0541169ac40c0e28424e04485403039878da905519338242a38c0e4106068a242a0c3c4668d900e06069012151c6c8010c0e40333d6f1624,
  0x80006060e066208060138878841801600558e069820023233e067e0d12105c30800648c4b595231ac225850711a25070c0c08b4226df100630cc20f81a0034c340032d15220370a526,
  0xe1e2e1e0e1e2f0e0808,
  0xa118620045411c0310c0208c221a0030a08a3886038861004022d02428b6819ce7091c1300a0a86e0100e380c0410b65526,
  0x849544393c90a133089a30003810021dfa41e5e080e02301c0404bed884f6e3a1956225f6cc1631842eb91820b430d6ec027b708b3e409265c54bed800bae04f54ea2561410fc4f8038088025530e04630cd94012b034486c18f7a4305d738393c802a0dc90a55305d70f2525,
  0xcc0782088358180082886880884dcf1048a2dc008234ecc040295888fd76c065c650635624834e8b4b06a463460a053c7520,
  0x6060616062607860808,
  0x305600b83490680a00a00d8430af0128b480304694310690304696a1fb8e31f117600a0198b28110084ad9ef01d0148ab812814a26a668e6625,
  0x950612860a06200e1c2202341c06030ec40a1c8e86181c2617,
  0x1d4d0100800c683042118d65a1c5209c05100a210901d8960398010100721d60999e50200c008a0813a5521,
  0x1048f07040c0386009417020cbf441087041110320b0b001e058a0c1c261c,
  0x5c707681e7170e0708,
  0x105d10246890e00402a141e1c34d10c0cfe9606024e5d6d8e3518,
  0x832310104cc402002a4888812125b02a060a00334218e004390008cb020388e361c,
  0x14888018082a01a06850100c22503c59aed601c00c8a0038001802684bca038ea3710a1336461e,
  0xa028619a006808c10214502f050c84612c0130418808104454103481a61604246e8622b9a7d60ca8108021102169823a09f0042a7620,
  0xc4cc525685580608,
  0x5c787965c7875e0708,
  0x3588daa3588d0e0708,
  0x41118f010562208ac10821066075904622383c041489c5b30e251d
]
    (by decide +kernel) (by decide +kernel)

theorem part_45 : Infeasible signs 6 parity (traceBox 10 0x182aae46ea2d09ab96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001176107100111000007116701777877 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbbbcbcb5ccbbbcccccb5bcbcbbbbcbb 0x1c3461329628c8d8e9245a4153b371c30531d10b459faef0ca94226304a34025f
    #[
  0x86820087478440488685c6806240c00580520078662c409e82022ed6b202260a3520,
  0x1030c0c1030c0c10d04b410d042a0710,
  0x1010d0125012d0112000000080000006a000c002c000c009a1718,
  0x7c01740e2c09c00290ca41ce00e4866715c8399d73e003e18a401f01a600910c2821480536a1400a439f030a0252452230f95530052026e105055d001438a418a4a149c9624,
  0x16401601730067021618cc11602a3181c18ec31d82aa06d8003800723290e6e007410702c008b02124021037a48de0bf020700f5081d49d8176c529156489d993b2a9623,
  0x84808c00c103084650c2200640d4383a480e4618242902e80800442a351c,
  0x2008a80a18188603e132d898340328902707810044000931021307304015022810b2361e,
  0x44414046424180460ccf46c844880d50064e2682424e1e1c201c2846724ace5a3520,
  0x58116306005469b829c2db221001a341613,
  0xfe0cb001b8233802700bc0a18206022004f22dbc31e86b5084e02ec1289c51051604a02ae802709b4187831010a73d2212b130d207b142e09ec32e028b208d2a2c1960a3f0856b98464b1c9628,
  0x12e125c07600f5083610480ec01080096525c30907d84c5c16cc0928c9709ea099c359a412104a915032a2412019f21786420c381496bb3c47130961f,
  0x8420402808844028081098210012011ea138280c48a0abc6598062594a2984231a4a22ec461d,
  0x8040810082409840808,
  0x2f103e05c0417801f068055c001782a0319e31bc22f803f123e103ea7f805f0340b780637cc0f138027820d0349f125e7c40407accf187e31fd8c0041f82e1a7000378e603ac060fcea527,
  0x8060418042609820808
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_46 : Infeasible signs 6 parity (traceBox 10 0x1332af46ea2d09ab96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001176107700111000007116701777077 0xbcbbbbbc4cc6cbcc5bcbcbcbbccccbbbcbcbbccbbbcccccb5bcbcbbbbcbb 0x40475c033f
    #[
  0x20e1a0e020e1b820808,
  0x20408041201c20808,
  0x13214f3501062193bf1ec07105a193bf1e2513
]
    (by decide +kernel) (by decide +kernel)

theorem part_47 : Infeasible signs 6 parity (traceBox 11 0xc1133aaf46ea2d09ab96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111106000010017010107100001176107700111000007116701777077 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbbbcbcbbccbbbcccccb5bcbcbbbb6bb 0x3260c7d72c6c6a92ca8482997ba4456c6d1205da69669e38bdcd2cd5d66153962849baaf120a94724561e31158a10bc4325b08af411a551a013ab4b
    #[
  0x18401108671984321026310d1088a11000759c210048be00401946a110c128402182408842228626988e538ee5524,
  0x400002084001881088122048243008900ae1c5288821c4e2618,
  0x840e121a8e811c800c428aa6a61e0e80001a00000e6a2616,
  0x1c281c181c281d160808,
  0xc041040d128ec1a4a2084224b0e718ca4188c310b0c194403c200407a138085504021118091160009c5521,
  0x2d1db71028420063e9484090810504618d5911d81034b2d801b11a8203526a040d09f4a71440a5116090852c60344c6b00287034a085c22184433a480a58101820c159ca524,
  0x30a253012c08892102103c034801f382e02240300450103e4284e9c0999430ab3a900b80ea80b023082509c0b1026d06c01a1040b050501ce039807203e815000d90c20071f05eea526,
  0x2f8c431ca000fcc1784ea0244b07ce2b80b6081e55b441ba0a630be42d840f80371a9a70dd6298e7049740369a25982718e4813c43f144f883f103c813e45b303e318e6a524,
  0x2043908ac0fc0200173393c5242a004c204014f339180110ab003472204fc01dc173388909a71dd44171ca62b0b0b822582008418881500c91c7278d2e9523,
  0x4802000a8808d2c001cfa80afa30993f83c80302b4e88c0a89044d46004d440062513e8471c5b541111fc03ad6a78cf208d2c2001511824e204a3581d9e82084d440b4079a135120cf4069271060a898e1f9d10b6a848a194101c1060fce141c18093c264207e2d1624,
  0x88068008828109498070440818210000a004b86907502600e801841a0b86786b04588202600619cd010c5040806960ae30254860811608e6625,
  0x2346118411810304328e2b00024e350225cc49848e0ed7c4f1061bda41c483ce9844d7e9384e0a2016843a6e37d8235014060f02329023440a0a0cb82b0011860ca6b521,
  0xe1580200002028048580e1080a30002092e21280600048828025004839a721182e028a61194f2a88600ea4622,
  0x4000450040005900808,
  0xaa70ea8a72aa0608,
  0x106b28514f15f525b3538404a25448b4152c2515,
  0x39658e59208ea823c4faafac0610,
  0xfaafe8f92fb00608,
  0x30d800260a2808c12153886c224310206420011149e69018d548300d140c6af038c898451f,
  0x1006104583c003909080201a2d8601c01300e018310842cda7a1c2341819048a4728921183621,
  0x1eb87261eb871e0708,
  0xbcebda3ee3da0608,
  0x28860700a64106048c8528621008643acf290b2008d4810ea3982821a2e6bce4619,
  0xe21808480240888412106140e201826029ea00808081c02000403528398e2882ca008202c0a012092828e608984624,
  0x5d397941db871e0708,
  0x2e808f0c7801c1070e7200355a028180470b952ab0c25ec8003432d0156cf3288c4385a91c2a2855cfa10e18470c40e6468a868f221dcde791c0470394c1c0275a9525
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_48 : Infeasible signs 6 parity (traceBox 11 0xc1533aaf46ea2d09ab96c0a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111106000010017010107100001176107700111000007116701777877 0xbcbbbbbcccc6cbcc5bcbcbcbbccccbbbcbcbbccbbbcccccb5bcbcbbbbcbb 0x8903633c71919a48acccc2a72ca94a1220aa5a28e182842b5686d156e864eabcc20256a98c022b
    #[
  0x14000c000401aa0808,
  0xad005000c00b862e003002c20b000c00918421616,
  0x402c025000c00b082c003002e18b800c00996441616,
  0x1014000e0c26000745be0e280e2a170e,
  0x3815e8108092c012021101229c4038150411b18e06711718c1202f017a38484974048471789571b112c297c8e022559c6812125cc2519c5ecf00e065e30964252bd6a9526,
  0x820490087010010c804980836042da892c270f,
  0x1501bc07a14842582ec8215296002c0a6c0580320d591108338116083730b06b2393489b382a6a6126ce37a3d445861626de3bd445860b024208b0085137ac2c890989526,
  0x38c28443122851c4080e242a160e,
  0x31828e85264055d811c608c2bbc018c21682e004a2c861044180610a1f805c8077c6044418c6be0008cc11c00fa4580e18c61f8411c23f662f5408c0047811c42d0e1b0008c804522d0e08f211c80450289ab529,
  0x62b406d4a067eea033c7c0983c90217d811d9009608a01282036d4a0a3bee008d0420b750234e180b04518d3861894100af640e4a082477dc40a934b17cb840c56012f3000efb99062b0852d8803f743296c831fba162dd41c2dd20202b593079081a7008315a20233c02eb61b1626,
  0x718b8894009973c9cba71c160e,
  0x3115c2ae056405b04ac0aa42d80a6281c0b2081c1bd0390cbf100c01003a0d4041386f133d44d30833e203032a3111094aa116d6036158007180d65b10802d31213e203031c9528,
  0x71996f4040a12c143240e0d003004c102925410011976a0a40518082b8941e0c4100825418502a3a200841289a5524,
  0x5c950117c138441c01728bc68f023c81712fc76818bc21704e005f48bc0bf417c6bf323e6bf1a3c05fb11ce1700bcc2f48bcc1720bc47728bc25f9bbc6bfd0bc6ef423da9527,
  0x18018221c040c0206825202c058cb016020001021ce105503c0244144690c44103840306440a082002a561e,
  0x808180e041415820808,
  0x204ec10c22e0506ec0bcce0080650c50a08abc0ec420020a082b0008ab1050e20a500b0080c800b0044a3940802c246c2ee5245d044a0a220c2dc7527,
  0xb1600c02e366c5442c00c01a0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_49 : Infeasible signs 6 parity (traceBox 5 0x31c6c2a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100008010017010107100001110107100111000007110701177077 0xbcbbbbbccccccbcc5bcbcbcbbccccbbbcbcbbccbbbccc6cb5bcbcbbbbcbb 0xe9c36576b933b464aed828b5c99d6eac57aa9539454aa146b654c99522240c6cf1c34bbd8d9854e595eb0f28a94926520a3470c63699c52eb6862110ab50c11b48251600e6a53
    #[
  0xc203040c203460c103080c103c60710,
  0x239e79e20008e19629209e08832299636c0618,
  0x2438541811c000714110121c2784c037d2a2710,
  0x1848e909cb800838f8400908e14842c0c8c861b168a1880ea2618,
  0x2011202000005500004001400040058081604d21716,
  0x6202e51c820104b3144510c1e05e402082410082020c05608e5010614189140c7a0c6000c0531069b1472186020780410482010401800f60786745c356144928a219e8124866a1cc42a0c6105c9629,
  0x143894e14389c60708,
  0x5c607301c817860708,
  0xc844c5864a0c506680c2864619052c0980cf8ef11d5d219096087212942192c2c03f132da0c0dc492401fc20c23c471810fc80c20942d829fccf119fc07f5030432e097c9527,
  0x28384541038ac60708,
  0x45095204409c60708,
  0x44122b16000e880b288802820a08000a9a80140008206c2617,
  0x343813615389860708,
  0xd181a4868906920d64340ab811980b201f40bf473d814c0a3e52fc24d0674313419d080102ec04340c7014e80e20a3e2884265055d0d564824c77860915c45834606de9624,
  0x1109b400e02fc3a1069041d022042a0eb402d0a142aa08740a10720094025c2cb062c0aa089c4c21408002045c33084771b,
  0x1428d84244818e0708,
  0x342859804489840708,
  0x401040c14385242c0870810108980710,
  0x10104043098a0808202082898c840710,
  0x86024808602d60708,
  0x422846582005a046818020e08e128200aa02110ea0802e6405a228042b00a1d162130a03286a009a328aa4622,
  0x1458136155818e0708,
  0x870850417872f18350d28da6c1d20065200c0a1c44384bd01882a3844a00573442103424d868e0b5602f433c8251122c032c34d84f42d6011b09068094141a78d4043ec9624,
  0x3870e2240610980708,
  0x261e161e0b020011020e0010161c0416081802160a921716,
  0x97023408702aa0708,
  0x29005302e71053046809ce05ce001b0b88053b00300c84084c101b09f905a4002208450b03004c000d003702e0007d02cb040d0c1402a8061b2b1182971e,
  0x8c025e0952042c01354116404a0261a8230c182210f9061a808e810461cc302590211800d4086a088583044049808350c088408c08f800b2046a8308c09f204359aa71f,
  0x440810008000230483304ca80001c04c280a42000408040000e46800051823719,
  0x105044410504d40708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_50 : Infeasible signs 6 parity (traceBox 5 0x31d6c2a596b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100008010017010107100001110107100111000807110701177077 0xbcbbbbbccccccbcc5bcbcbcbbccccbbbcbcbbccbbbcccccb5bcbcbbbbcbb 0xa0cfb443130cbb4221304a340265
    #[
  0x1cc07321c9079c0708,
  0x9080c30061e04050c08340694170e,
  0x7a1f47a1f27b1f07b1ec0510,
  0x4c5131a4c4138e0708,
  0x2c80b2a2c90b940708,
  0xf1442258c4c25904bae1830e0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_51 : Infeasible signs 6 parity (traceBox 6 0x1452f2664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001110107100111000007710701177077 0xbc5bbbbccccccbcc5bcbcbcbbccccbbbcb6bbccbbbcccccbbbcbcb5bbcbb 0x1e38c4cd1858e598994486b7492232098c726500904625314211186576114a825720120aa9
    #[
  0x61a0636065207160808,
  0x38016019008810a02a141822411600339d02701440db18582140061871018c60f1e4073039a1cb9200702482a845411c04c0080b162090028498138081181900c91e787143ce762b,
  0xd2fb0a36a0630393830342a5c500c0e40516008b4d48181c3266dc2090a1b27c50060612c7502eb1820788cc8aa509d631e697d3090a8c819a2d5e68a2a3128fd2c2ccf45b0398230397c00c464b590860704121520ccf00121520fd2d4181c728b088060608303481e23ba066820303104856d152a,
  0x3488da23488d9e0708,
  0x5a8061935504461054120024006341674553066c042a59581118c0e1112095891906d90c566a083981aad2cac0cdc124165605782854703025605b2203862b0aa625123194411e69626,
  0x618cd030239806410680412013408c40432690df3013309802489406c027d00805b6451e,
  0x2918a4029046022938dc02900a427d59f432619d8a37114c0f508dccb632a06610ad8a0d00a4437422d0d2114c02228a472d7b6426f09f5e0d0b9c229114c8ee0034029e9d800da1d92990b4ba952c,
  0xe30960036c1298ea80cb801b4143005c04742b481a41bae045269b40038429063c210c8a8886400b830400608643491e412c014803a113e0060d3a803a050c21b40322c75083020e831d769628,
  0x1c008ee0924088100805a520a70581969442104f20861c23d823800b1b300000ad6c0280e09840cc605c28400824100002016a22c2882d2f66529,
  0x80602090042482090c844510f20094883095820b228645661409950a4743dc5c624740f47a4521,
  0x12becc30beeba0608,
  0x5e81ba05e813a0708,
  0xa020d1302800160b4101e240201020188b08421409441030228348008018e40a35049e45258048ac2008184e3627,
  0xb1a16039b820c0c02061a0818921e9e030a0e000002b804e60e261a,
  0xfa0ba0fa0fa0608,
  0x9005400102e435c302c60901d83022844b030d2864c4ba42a5313142b0d30a09017c280184010223b020421082bf1033424002c13d09614650104e1511750ae69aca0c10fd0d6fa5b6952a
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_52 : Infeasible signs 6 parity (traceBox 8 0x548d1145af2664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001110107100111000007710701777077 0xbc5bbbbccccccbcc5bcbcbcbb6cccbbbcb6bbccbb5cccccbbbcbcbbbbcbb 0x80c1166b13040189a8d
    #[
  0xf3f03d03ef3e0608,
  0x1a3ef95a139bef9798e150c,
  0x18380984a21004098460184a0d8082c1e2410023980422866000a2010221551230844298680d914418624d104010c273ce4627,
  0x2f22f42f22ec0608,
  0x308800482104864000000aa5562a0008032141cb0472201604412297c9cc5220164e361e
]
    (by decide +kernel) (by decide +kernel)

theorem part_53 : Infeasible signs 6 parity (traceBox 9 0x2b454ad1145af2664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001110107100117000007710701777077 0xbc5bbbbccccccbcc5bcbcbcbb6cccbbbc56bbccbbbcccccbbbcbcbbbbcbb 0x2444c1502613c718e9a6c261329658e5153b2324b3480e6b2ae460a626a344064829d4222d040182a5b
    #[
  0xd20404040e300ca401c2538401000e230c0018ce6380a3008057844000de110d0511ee620803084640150333164d93e5526,
  0x5c4179e1cb079c0708,
  0xc0902628802188203d02a1a8241882884a22188061a962008c21a8c2708ce318242a102010e808884091a310b64624,
  0x130aa40130c7150f18685313e2402f21440067ac042100bc41300180df39952214928cb610f06063531990384c0518c05651137cc6c081890f415c41300f16df7363e9526,
  0xa0084813c0c12182a087a1188513144909e0012483ddc6e00160078a18891c40dd0391418885c31c852e423118810016a090a18984900c43299c0585b0406220c441b900b5a07051eca527,
  0xf3f03d03ef3e0608,
  0x1a3ef95a139bef9798e150c,
  0x10e86a818e84a60708,
  0xc82c008c80ba0708,
  0x47002e023c41786472a700afc0a80a47045e029c217a017060e32fcd238a2f114e4afc80b82a74cee9c7c15384ef151e03bc00b90472ea0385c09b842f085e21dcb3bce9624,
  0x4c120813980141b8e70d058051803184394540a4148314019294da18c4200134e2004200348c0e47480114610434e25622,
  0x10a994e703a01e42b6c82d20d4631401e28d4003a503823c881d103ac4fc016940eb8f2b038c4410a710f276e4a1680e46b168074288982dca22812e4a520,
  0x120447284a3c8a83b90a390024a0c00854e410ea22024138ec188a2280a05802010bc218a4461e,
  0x1e084130430e25300182a0c41a8a00420ce1000180918000400042200884b0d6128e18101800a802143224561f,
  0x10b1020391a0080c432000000541306818008140041a344290a844124080505106859044108c371e,
  0x10391e39e48a098ce46288147625400808088028cdce4d218d08eec2014c69811a10ec451f,
  0x1204080402000e001000100000018c0810,
  0x42521060010c21a5010040321c6650c0800cc05086710020990609c065580a2230ea195e201d64202c618b65523,
  0x2004442021208420330022ce00398c9a042398d1e2a308181e413390c04a314a4446510488c624522
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_54 : Infeasible signs 6 parity (traceBox 9 0x2b554ad1145af2664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001110707100117000007710701777077 0xbc5bbbbccccccbcc5bcbcbcbb6cccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0x78e30f34618ea592c518f9220c7c72b960ad0c60a5bab3440663699422a70401919ed
    #[
  0x12a848e529a3c0c9a12a814b814aa12260f,
  0x8655d29364d5c0f59a940510,
  0x60342208901104431285c004a102c6c08c6160dc41002258d22104a348d2b1b8a7284e14142b0020a1710228f4148265526,
  0x42409820524a1d1acc44130000125204908c2390888070491e1a90021006e361b,
  0x86040e1c289103cc0f184438d9c0710,
  0x1fc0456150c8168d15085a52e0be59515097030b5a5c12590286522802e0115b0b9245548a89a031700228e16842d40b823984fe15a0022a08ac016cf6ff9cc939baa523,
  0x224070046308626128418907c006231bc0b51505098e01c14122a0c7062331d837a01800f9328841894ae023e0350218c00b2b505255018b59b984b5093aa521,
  0x200048000a0a00820e34d050041008061440209b02712,
  0x50660084e89618c8048fb4258245503148102002c290c1c6a0c019e148504cf68041370762854f1b47166651f,
  0x30886012300480064b11804040100084910f408000b238090e460691c0480013842c361e,
  0x2050351620c022c759c20c41a48606818240c22de1006194b08c305e310300251d608ce200308400ca0cc561f,
  0x10c869a8f069a09189a1986a80b10861b1c86921406c286242618,
  0x408644c648844612d6040e00cb088c10044622252e504046844a04c8203246b03520,
  0xb8802c04eb9002c008b92bca0610,
  0x16218e051b19fc9a94350046046d09b1435e46011960d103528d1b1827145188542bc081b295110d01fc21b50e195432e000da38a638a0e3c9520,
  0x821010254022814a420050a7041391191274e8d1256c08f0324251d
]
    (by decide +kernel) (by decide +kernel)

theorem part_55 : Infeasible signs 6 parity (traceBox 7 0xd1545af2664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107180001110107100111000007710701777077 0xbc5bbbbccccccbcc5bcbcbcbbccccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0x60b1463a10910576c3d9f8e54e30531d49e21528643e10130f5da0131b65
    #[
  0x168c2d048829cc096022d022a3e8006786441a58017080b00730a862d0c016941614883bf87730016519e011087300cf18b8285877300cf045a2970a0b0c2d185a305a50b309625,
  0x8608d48c810a043700303c9300423f0c4463d025c6d515096082904aea00b865000a8aa628c0c68915483d303803241a1a0c3d90e1f07144483cbd6db4357c120a3ba9526,
  0x543199e14c09980708,
  0x70040d214a71386113404034ae3a22729c060144571ca44028a4c4c5008ab2842f040cc0362268d05c0c6583ce5524,
  0x100c4188818044020062c01019040188a03d0a40094c398425116030990041883d8043100e501a01810731a24623,
  0x505251009ac903c1408023712600070080e98446813404471181c0e3619,
  0x38690904068e9e0708,
  0x14989ae14d89920708,
  0xc823031006018180620671d84b0d080128848830cee1c4288038620a2430a22600001806066561c,
  0x1a6031a648a0d3100279610d32416cdf064f2d08279608699010d32070e88011520181a602a1a8885c601237743a93d452ae30027960cab8c1083f4327968e4f2d045c5e581a616171791435134fabc28ed881b8c104489411225203b628206988e55c6182796689e5a53b62311626,
  0x4022100a00108a388062c024100c0298a20a8c6180421910208ac2409020d0c4328ee3902881e6431224621,
  0x1c2880a1c4088e1c404101c4848e0710,
  0x347919c347919a0708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_56 : Infeasible signs 6 parity (traceBox 6 0x15c2f3664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010017010107100001110107100111000007710701177077 0xbcbbbbbccccccbcc5bcbcbcbbccccbb5cb6bbccbbbcccccbbbcbcbbbbcbb 0x80f1c552c8c82433499cc1628a5492cd6864121aeb1c318fa5f14a2c4066969d420261e9140223
    #[
  0xa300a7017400880158336051608ac15e800f00b008ac327082501ae3094035822b001e0278d1416351030417824a0aca2084c0d461401190090028401104aa085609a012892b11cca0b741b1660c5c1e294411a8e962d,
  0x56c05180d6088e023816b04130064028c13805091c8e31440098009087854502420e09691c01941140aad10ca311d3420184043c023877a8232303c35e810996651ea33878b0f269626,
  0x644159e24b059e0708,
  0x100e0c300c4e110c0808,
  0x4d42641c6824a19500df0a2888520a8e24097c2243190e0a10fcc5410a862a797c26f3150a0f0b3cc1a10a9e5405402ea017c4a5003c2ef6abd73a6a54a0ac0500d54190adf09bf89529,
  0x16d0cb474220a82d7005406b21008d7305406b03046c1285664029016150900a152a5b0ab3304096010030210a885510a80153900f170c5c34251010404a5b080e054e9526,
  0x180048000800200008486088c0904ee861c00060e8184018205860808920876280e2621,
  0x2110a824021804004f2050880020080482882112008832191886642040400422332492c100b0986120503cc83627,
  0x10104e810104e00708,
  0x603188e584168e0708,
  0x9b021504580085030b065808b21fbd030b022c002c0bd402c81058122c0658162c14580a2c1e2c1a1500b2037a06b2025809a70015002c0e2c0e6f006f02b20058104200c8a29723,
  0x10a02000051487c0015070145b1b038002805028143a1c040001204ac271a,
  0x8202e408202e60708,
  0xa020b26020a02a60808,
  0x35c02f82ef06e828ec02f809b04a6005c31788171dae0d10005808f00762afc011a417102e405c82f845f142f03ec08980cb0d4e123c1f603374c2e0a0c30582bfb42ee8bc10b8e9626,
  0x20000c00000c800082910816d8000080010000301808091c0104804a22719,
  0x60c0308190208061a0a30281014020e0222020e02a61716
]
    (by decide +kernel) (by decide +kernel)

theorem part_57 : Infeasible signs 6 parity (traceBox 7 0x9115caf3664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010017010107100001170107100111000007710701177077 0xbcbbbbbccccccbcc5bcbcbcbb4cccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0x80c11b4b0f0498c01bb
    #[
  0x3490da23480d9e0708,
  0x22e00343170c5c80b908344104256001a0882049162e34ac0122227c0209c0c02120105006109f31f8727c04fa8416958613d00d200c2068209cc8b0077309e5244e6a0077689f813fea527,
  0x54c0500cc426ed196402c826a80f93ac832c951d08d500462474011804638d432c82470cd59be643e4c354d8806b022c8e472cd5116467cdab21ea6f91c823bca522,
  0x40186a010e91c8672eb30564271084c4ab14b184cc019980026223235c94270321c8199161ce64522,
  0x644159e24b059e0708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_58 : Infeasible signs 6 parity (traceBox 9 0x31c6d09155caf3664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010017010107160001170107100111000007710701177077 0xbcbbbbb6cccccbcc5bcbcbcbbccccbbbcb6bbccbbbccc6cbbbcbcbbbbcbb 0x58a305244072bd18a55b08a45a2132864eaa9c2026260166a8b
    #[
  0x30304ce28402ce0708,
  0x1c3cbd03e1f31b71b7189d361510,
  0x80825860180912000b2d10e00856a90cb44266000004423a04024b40846884340000e0361f,
  0x5b50084e0088c03502785470e8c14f375860c108f0f200f004c09504c4091c6042839e2b00380c42ca0407003a0c2325806b491c8ad09d4a828058cc43a6c6a3e01fc9526,
  0x1190f053002100264021002e2170c,
  0x1808138144830269a87be070c,
  0xa04018000408030100c28010400562180e,
  0x8f42001038006952adc22680c114b533186a04650290888e114a4c0e814315cbc451d,
  0x800488f011030010ca00040321400010808820328259102040a61180402864461a,
  0x1274134390601e20403500100a0441003902e480018220c24dc0382304004412804102050399728e471d,
  0x4c4188e721ce151552148cb004441046ca87a410000101aa128e219041e07c0302a551b,
  0xa0320405074aa0b0d0303254061a0402804810700ca42714
]
    (by decide +kernel) (by decide +kernel)

theorem part_59 : Infeasible signs 6 parity (traceBox 9 0x31d6d09155caf3664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100000010017010107160001170107100111000807710701177077 0xbcbbbbb6cccccbcc5bcbcbcbbccccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0xb962a636cb542d14cbc5228b44bbd02373ca34e1a30aed90964b651209254e411f8e51a31338a41eaa4425f0c994221b0494c02a5
    #[
  0x14716008440c2004a4146948086480a448480a40b0600260e0040c6a04448c0400326725c7c3525,
  0x616294594516298592e42f3c0610,
  0x1422320a958681609050366132a046a33330612c142894e4341081542c362a858ee83719c4261198ac764525,
  0x8a0c011304080a8e0c268424840224131405129b3048001e0e2619,
  0x4f7c1b8c6c8221020cc60655292154a40718d01f3a042d6b01c634016b505253460b5a108841216b52b4848233180954a4044212bd08c6a4a6008840c27bd513df0ac6b71a9298e1c62a154a421c623154a46a4a6005ad44718d2998c8427bd20441ca1c62146f84416b55816b243e73311086a1107402d69d152c,
  0xc294846410a0c604484d431e2a218c880836a1350d90e3c04808205bb8903486891010e940320070c08808b24135103800801e0940c29aa416a48f24ae67626,
  0xb009000b00c80708,
  0x60834820160012008211408004e318018c20a1d94c4eb0327ce6256250d082e73a8d042715894fc4523,
  0x1922190421002a0d0200108008088188023986a3302a4b02c88960a30a24214020806124e0a83a461f,
  0x40822c10024040002808409180111205822009064282c01904480080411840c8e371a,
  0x53469602004351a8422a0828a7619004ab45344ab21d806b10d4615045c42a233074d5854a0a1a2c66b3956502a2596d725b50552aad2cc798201520286805828e9525,
  0x61808a1800a080740082a09988188d804008238cc280102d1224d95aac10470888409d000903a88e4620,
  0x61891488120888202711991406720005420f08100462b0498c450d310182ace098147c451f,
  0x9e808005041b870e0600000f800282082a14178704a42a1c926a0e261b,
  0x11125903e038d4209920204a800420028e0007468ab46e84c24060208604082558b6461b,
  0x260a8d06268f0610164c260a8906268f061416482614,
  0x288c218a800024010042c948180c008002098a2028224196248084188c8221aa121a83a02298024180a2c0c84623,
  0x15e04c00ac148268002b02b8ba008ac8fb1ae4e151080015033c015182841501b468e81b446d28d828352baa3630d8c3609302831704f5e085424c233dca3702b23628af09527,
  0xad870a19ea456c66108280c145a640ad947a30b674c860491a3805032dc042407a0d0897ac6190d9922cc61e84661966396ed1e860f11d6431e5a6561928e081840147ca524,
  0x3281b5061c31d00194415814d3456187083982ad0194044c015821c053e12084158290195a8240007009f092010ac36c8e3910e6495867b1a6509942364f0e02bc183840e751c8e9626,
  0x161b04000181b290a006100104000120c0c0900a04028261a4588436110100142790802070b9fc0e3624,
  0x90cc8202474c9e824243034e02546692d8464b404a8256ced01d52583826351e,
  0x290074040008000b1e0190240b00c3002208920810264b2820c82209142290ec18080300ee810241ae04621,
  0x20621000140702858740c040046c0504190107d0383014251b83020158e271a
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_60 : Infeasible signs 6 parity (traceBox 8 0x6d29155caf3664a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111180000010017010107160001170107100111000007710701177077 0xbcbbbbbccccccbcc5bcbcbcbbccccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0x101cc1462a714904425b0ca9422cd04bb40237
    #[
  0x2a3842e293846c0708,
  0xfeefbcf8efbe0608,
  0x33304360a40a260708,
  0x48440259180f0369020020127108009b820241e416010001474982c86c220b0de4361e,
  0x2128846c6e1c70452021b1300610,
  0x8290896046c40668465e886a4688528c1442410e1010cc104c46aa464826351e,
  0x1846eea50406862b149acca8010a888f2332acd4665751897a8123b8d8a825b29ce6451e,
  0x630068f0937054e063c0630170c,
  0x1b41de23613623611e1b81a20610
]
    (by decide +kernel) (by decide +kernel)

theorem part_61 : Infeasible signs 6 parity (traceBox 6 0x15e31c666a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001110187100111000007710701177077 0xbcbbbbbccccccbcc5bcbcbcbbcccc5bbcbcbbccbbbccc6cbbbcbcbbbbcbb 0x0
    #[
  0x7e2037f6705b6007fa0510
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_62 : Infeasible signs 6 parity (traceBox 7 0xad15eb1c666a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100007110187100111000007710701177077 0xbcbbbbbccccccbcc5bcbcbcbbccccbbbc5cbbccbbbccc6cbbbcbcbbbbcbb 0x1c346178965da5145925d641208e182842a56ca1945b59088ac12b96c6010fb41
    #[
  0x3ae39802c06400c052b8eb8e0610,
  0x400a07404ce21a16416ec04e2e8e0e0200501202020e272ebe4e351a,
  0xa0452002a05480808,
  0xa8f221a18ae90ae92221a2212aece260f,
  0x1000c028088100c26012e808a0030b40e0c0e26aece2615,
  0x2f86238d98002f8d7404a8021798f00aa81550106b81b000178a2f822f8217886b8fb0005f8c5f80a81c2f822f8ca81283922f8d140a178e2f8677b0a8009b8417966b8ec04ea623,
  0x2a1e12260a1e330a0808,
  0xc02c39802c00eba23d6bce0610,
  0x3d8bd4bd83dc0608,
  0x552c64452d480608,
  0x6a26963903d489a89438c3ce0610,
  0x11e08b011a082a0708,
  0x1068c00c843ca221646070ec70e000203ae44002cc0c00dce8c04da0052c102984fc25e5e4a3525,
  0x3401a2021068023160824e369d4410a409274c1e08838251a,
  0xbd43f83d4bce0608
]
    (by decide +kernel) (by decide +kernel)

theorem part_63 : Infeasible signs 6 parity (traceBox 7 0xad55eb1c666a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100007110787100111000007710701177077 0xbcbbbbbccccccbcc5bcbcbcbbccccbbbcbcbbccbbbccc6cbbbcbcbbbbcbb 0x2c54a1b0a648d9512051a8fcf24f3890cd2cd66e6168b812c87ca28b2441788e18b1db18a10d2d27864d210d382482bbc022d
    #[
  0x75877875874e0608,
  0x3d8bd4bd83dc0608,
  0x2a0c862d0296ca029a2d028e0610,
  0x8040606070006064606040814004c0608060f854e1715,
  0x71184536453094742010890dcef178844c2213b20c025001c01e01268841028068841a451f,
  0x1bc00c298ce2482e80d46cac00c01280c7615c02401282ed02e9424128803d0b1fa7c0890a1801c0018009006338f410610c4863118c65798c564a0a88231047c11e6f37e3109bda9529,
  0xf493f31ac2b02dd406318f46a9109888632186071c15a5f028481e02c041e299c01624a002938c4120792004c20a42b030584cf40c46441b100926130035dbca20e2ba8016687b09529,
  0xb020b000ec6000008041801000e2e12a0d42e0e2e0e2617,
  0x691208c5c451c503031702128a1141645604db8945463dce183171a0c5c2a1fe403dce1a1fe4c062d1a51580ad0f1172d4218b811a4480128a6862e265059207b986f73a104a289aa7870ad0c4691270f7392fd68095a1c0128a003171c5cb5253708025150818b4c3dce389456b1528,
  0x28216c2310530390c4234003087f106240e140d8c78287e50e00468c4600f01188818940601442134046802a3070006ec5484144c7c90c4d26200df82810fc24314f80036e0500ada454307e73fdaa52a,
  0x6a269830e45489a89240e34e0610,
  0x82c39a2a005440a0e470eb8e0610,
  0x182418030806074033002410812502014080388822461c061e441190173877004c361d,
  0x9f05ce9ec5ce0608,
  0x104032010ec23430c84c3220080600533328403001a8004242339ce3618,
  0x3018c804e20b09ca244023400210690b1222010803ca7003aa06cca7084de214001ccc6f16891584523,
  0x1440010118c62342895c4010508c0825c21ad4ca7620ac5ec245a4184cb222aa1a64121048b4d14a040a4525,
  0xc9d0a412e80255019c85163c4a80a01428512423f4e2519,
  0x852320c6f4591e2c0160e2c310826f1160cb209bc92118b1658064705838b0c851321015032022c1e4426f68b121508b061559bc24208b094e769ce42bb20e9524,
  0x7ec7ce7f07cc0608,
  0x24c23c07d85a01910256219c1ee019c7b12158656486422a21594811360c8118646a438a807938a821060a823c8a28819599e219695945630642d87474e67ba4ce9525,
  0x5e20070308ca3500888c215018540681008162265151148233098204b5118ac4230170401c4521,
  0x1979669aa7657e4754d4e0510
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_64 : Infeasible signs 6 parity (traceBox 5 0x31d666a5d6b2d5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010017010107100001110187100111000807710701177077 0xbcbbbbbccccccbcc5bcbcbcbbccccbbbcbcbbccbbbcccccbbbcbcbbbbcbb 0x18238104c7c02cd
    #[
  0x8a99d62e2a6aa1982d8e0510,
  0x1c697661e4970e0708,
  0x1e497661c697480708,
  0x1129da58ff6d49d296fce0510
]
    (by decide +kernel) (by decide +kernel)

theorem part_65 : Infeasible signs 6 parity (traceBox 5 0x1ec5d4ae16bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100001110107100111000007110701177077 0xbcbbb35ccccccbccbbcbcbcbbccccbb5cbcbbccbbbcccccbbbcbcbbbbcbb 0x40498c02a7
    #[
  0x1221284040187c6400c5c66b087c0400054a1f1a2cecc58a8040325840a20550961829c6b19000ab00294b60385cab03b022a010002a030490c1d34440202962a390060a818108b48a910c22dba952c,
  0x800212011005c00482400a480020710,
  0xbc93c2bb53aa0608
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_66 : Infeasible signs 6 parity (traceBox 6 0x1021ed5d4ae16bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101115100000010077010107100001110107100111000007110701177077 0xbcbbbb5ccccccbccbbcbcbcbbccccbb5cbcbbccbbbcccccbbbcbcbbbb4bb 0x8034b
    #[
  0xc18f0e0c18f0e5c3971c0cd83a80710,
  0x18e9967be3bc58090833139e0610
]
    (by decide +kernel) (by decide +kernel)

theorem part_67 : Infeasible signs 6 parity (traceBox 7 0x869029ed5d4ae16bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101115100000010077010107100001110107100111000007110701177677 0xbcbbbb5ccccccbccbbcbcbcbbccccbb5cbcbbccbbbcccc4bbbcbcbbbbcbb 0x0
    #[
  0x58460002a0c8600a86e3a82418860609c4108884b8a0098a5028160a8201a8220802a3c8a41188001b443a0b2480e880984627
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_68 : Infeasible signs 6 parity (traceBox 8 0x52886d029ed5d4ae16bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101115100000010077010107100001110107100111000067110701177677 0xbcbbbb5ccccccbccbbcbcbcbbccccbb5cbcbbccbbbcccccbb5cbcbbbbcbb 0x203c70d36148a612cb432ca34a1264241688e18c8c508642d8c32695e611218248a0145b1d
    #[
  0x1c9199c30e5ae82725ed067c0c396a609c96f928f9467029868628f86672a99652187929100a4072105009100a401400f8414019c22980a42da10500911050c7c79cbe0979f1e9528,
  0x4030508002814041434041404310408053404aa1714,
  0x10104e810104e00708,
  0x11185452120808424892010840101100111010804412bb148401730a404361a,
  0x1ae542991a8308d401196000423005f2c02108c0ca58213c0002211a00108c04a582208468339ee06108c2094f6018d3d14a7b8e31a72108d20232c01108d1c296074b61003c000008460094f70873dc0042300677284211a00211813c0010423494be5800211928a580e14b03b1626,
  0x261205010a4130e8800259340e1020111004206902088c020142351868b81e361c,
  0x5088b840064acc88a8822048a882204221c1a1e2614,
  0x308020040a14044704904160e26210820a27034188548a2a22620422198361a,
  0x8040864080409640808,
  0xa9c452000ac2af42704a520454c02e429688579202881e020806446244609100444602802b883c3605462b8605411f8208020ac00ac09102680483400ac444660d840db00ad0130c28c41b5a10400d8a0282056ab52a,
  0x161383be55443e5500f955083e543a98e02461f8014c6040a620122e0219f882cfc60922e24137a800298ce96a3049bd41122e0014c68448b83903b8083e50c870e020a6304298c0a1c340053180777804298c018ac424deaa014c600cfc601dde000a63000a630014c60a30fc60531825d7f24298d79c9188392319162b,
  0x1043a28322de0083a27322de0610,
  0x9080b401082b00708,
  0xe120e160e0a0f860808,
  0x14085840820206101042614085e00710,
  0x1c887bc1c887ac0708,
  0x8202e408202e60708
]
    (by decide +kernel) (by decide +kernel)

theorem part_69 : Infeasible signs 6 parity (traceBox 8 0x52a86d029ed5d4ae16bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101115100000010077010107100001110107100111000067170701177677 0xbcbbbb5ccccccbccbbcbcbcbbccccbb5cbcbbccbbbcccccbbbcbcbbbbcbb 0x2444aa502453c8b4e2cd34618d9654a5153add2498c80e1896452f36b2ad44065de1176824d2a34028b
    #[
  0xa0a05030100a0506000730502814284c1008028a181418130506014880202c101018a20702828483623,
  0xf9cfc0fdcf9e0608,
  0xfe0fbcfa0fbc0608,
  0x184c0611c806520196fdcf9e0610,
  0x82820214208302141e240a0c240a0d0a042c0682044a3e1e2618,
  0x10e86a818e84a60708,
  0x9080b401082b00708,
  0x18a84bc10a86ac0708,
  0xc82c008c80ba0708,
  0x460c181848c381480c2861b1444514387200210327108008b7640730442521,
  0xc208080bb02a86e400a80aa10081c5300dc05005046a19802051258684128d42b228c06a1c0c813189420a1b76a702aa916b132c07a0b4427c18f843682e5414a91cc124ac1c142902e952a,
  0x9270c283c60c0834b0c083ae15449c41612,
  0x10a020b8612491b2e02921204170c,
  0x38020082219842148424806200062090020202010804d018260922228a0198960088c0b04215282288a112126203a4625,
  0x4008b068818040c0688268290122a120900840c84a206441e1e1e0e261c,
  0x1a060a0e02030602860c2e080a060a0a30840402000800221276200c261c,
  0x2042a86a275c1082a46a28580610,
  0x3d6f0c848191611286f0b56188801118a8804c13846b088e20040b08c020b022000830060c0002b2144298784a9985525,
  0x40c64400fc0541d1c6c34af8c0a023821429f8b9231d1a441164c2421f8af349e7332260803f00900041110099001004422cc03f881023f02382e3087fc2453cd2b32067a9527
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_70 : Infeasible signs 6 parity (traceBox 4 0x5d6ae16bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111700000010077010107100001110107100111000007110701177077 0xbcbbbbbccccccbccbbcbcbcbbccccbb5cbcbbccbbbcccccbbbcbcbbbbcbb 0x2c54bc4025950999ba45de8902f75e678e28d34aa4c25f2c5178aa704a2d68922039548c4ce2842a949e1822af54ad64128b52a012cb67
    #[
  0x9080b401082b00708,
  0x14c85b604e81b60708,
  0x151698307115c019006455f19c40346bd443d0b0444e0844c53302064e59fc8451acc04e20bd04a182063870790190d3828718642bc0f002080acde1901fc46d2acc6198821011316c4576a67c952c,
  0x5020e1c10169e01020e200c169e170e,
  0x4081aa04481e20708,
  0x202032a021202a20808,
  0x14085a604281e60708,
  0x14b89a434b81ae0708,
  0x142e0e000881a010890012180a03070c004904006114041b80d06831580c2602ca048584a3620,
  0xc82c008c80ba0708,
  0xc1401302a08408867da612964986198b1400003080035e10c630081a4490c046188208494063186b0130a6751012c2707003c6525,
  0x13002a0a9028f08a831e02f428d03dc09d48f10ec015425b03c003c0996eba108c0bc000c43a18a883c70b0ec81b9e91702cc2da144002a0ae82a818a8411707fc03b04503870a9e9529,
  0x10c82b808e84b00708,
  0x14b89a824b85aa0708,
  0x108020d201a2b0b6e122e0aaa170c,
  0x10313032f03390372020a022a020a02a61710,
  0x33bc02597400cef00a688024723000676011c8c3102a8233bc044d9a0040a8320558213661e5fec011c8c1286b04f8fd008e46804d983033baa1366186778291c8c306770809b2202d448541301cef38b2cba062c2e0019dc11eb7a24a5f006df0104d9843a340250d6182d44a85a8860b515f1628,
  0x404824018521483229848110e20b0322050241028189e0001f80e084280028480c0985012832a09c038164212c4624,
  0x14c85b404e81b60708,
  0x14201e614101e60708,
  0x4185e404185e20708,
  0x134000800b00808,
  0xb400200f00708
]
    (by decide +kernel) (by decide +kernel)

theorem part_71 : Infeasible signs 6 parity (traceBox 7 0xa29902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100001170107100111000007110701177077 0xbcbbbbbccccccbccbbcbcbcb5ccccbbbcb6bbccbbbc6cccbbbcbcb5bbcbb 0x0
    #[
  0x446919e3488d9e0708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_72 : Infeasible signs 6 parity (traceBox 8 0x578a2d902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100001170107100111000007110701777077 0xbcbbbbbccccccbccbbcbcbcb5cccc5bbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x0
    #[
  0x168298096807a0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_73 : Infeasible signs 6 parity (traceBox 10 0xd32ee57aa2d902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100007170107100111000007110701777077 0xbcbb5bbccccccbccbbcbcbcb5ccccbbbcb6bbccb3bc6cccbbbcbcbbbbcbb 0x0
    #[
  0x10138601004202c5203060098400304e011061a008100c0c00645c800298ee1512c029aafa28650a64620
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_74 : Infeasible signs 6 parity (traceBox 11 0x988d3aee57aa2d902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100007170107100151000007110701777077 0xbcbb5bbccc4ccbccbbcbcbcb5ccccbbbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x0
    #[
  0x8002120010052086805c00682d80710
]
    (by decide +kernel) (by decide +kernel)

theorem part_75 : Infeasible signs 6 parity (traceBox 12 0x4a498cd3aee57aa2d902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100060010077010107100007170107100151000007110701777077 0xbcbb5bbccccccbccbb4bcbcb5ccccbbbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x802a5
    #[
  0x4043484ac70c560c08c0228e401497668e40c04a4026443ad2422c0c022a351e,
  0x48007f071e00ce217008a95ce0a2a0480166b40b104482b4a28152c5d260454e0b10b82a40b3c823f194f52cc745412100db298800b5a0b209508fc60b400b305c28ce099167358c432b410e6aa529
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_76 : Infeasible signs 6 parity (traceBox 13 0x2f24a698cd3aee57aa2d902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100060010077610107100007170107100151000007110701777077 0xbc5b5bbccccccbccbbcbcbcb5ccccbbbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x9922268280f1c6d26946982cc3ca2dd2490480e18b7452d110a95aca976be1933b676ea10135b008ad76af1
    #[
  0x3018ac50110a848804002228301920810200214988044a1c0e002020404030604c0c4404016703622,
  0xede001a1540a7a5444b1e8e36400190a208fa64153770246f108b79e28d90071b20024f4a2c190829b20404b1e8421620c3a6c092c78659b986685418f20c5a26dc2342a0a1d36001908146f24e0858800c8402b4c4083210b6c8184815f605bce58fa64a2de7f91624,
  0x8060d08a4a8020d142411806d0a21089489802410407400a380c33a9a6020c098ba461b,
  0x16020618e900e2808380018c4006080428003062804192801c98e321e7087194040e01a6022561b,
  0x2830008724302a661e000a480c042988c203b4a0f0a2058d4811e49d03021e64619,
  0x1782a801202506d00d014a1840a3805d638b4705780700080b90c2041171a08d184a4246080250550908524389652861010889700bdc7621,
  0x7c2174119cd0e801400ce214b45d8029807a62452d01c3d3828243921ea83e18ce005012db491119ec05000a1c14014d3148cc585b5407b733eea51f,
  0x7c208ce7c05901400238c2369f012f0162223039c4d51ac82585355411184770b1ac819a0238c1136f441150d641133554e70a8022320d7e2300d649522,
  0x15b0003209068a4090802a160c,
  0x44233032988290b10c4923332c846271798dd404618b130031128ec8231e88c5e451d,
  0x82088a049c2f142033279a928c00004688662613,
  0x5405583d904aa0b5c055916d0388690070aae150d820b0460aa6d7002a00a91608c6b0e84071000a9a96142a520000aab6d30d6350ac0a8c961e,
  0x48604200408826208ac130c2700c01a92e49c601a800038d63084230aa8101484048402808520c461f,
  0x151fa3c65e9360608,
  0x288165828708500a1c67a00a2021e114409500f464a26b2c228806c04f220341142acb11961a1c028a6a2021e1a1c25e8d2a40f241e5c1408430ca201b27438c9622,
  0x10c10aaa0d201020944d8610f030c040806e1614,
  0x5101ac05c01190451048e31440ad80e00108aab4f190a320ca20ca01328a8e086428c890488130412ba640b80e511acc7adc0238e5130a20ca0a3800a30198202413d669624,
  0x1094a63868588003ad10e19e0610,
  0x820c0d001a47389824000c0c02801e08b48608c0242616,
  0x442919e34c8d8e0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_77 : Infeasible signs 6 parity (traceBox 13 0x2f34a698cd3aee57aa2d902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x107111100060010077610107100007170107100151000007110701777077 0xbcbb5bbccccccbccbbcbcbcb5ccccbbbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x1c34d04c166b65091054a392c8c46e294688456d3db486087c5278200a9576b75
    #[
  0x4002300124c9e306009e0b700181a78492018446d0400c920924cdc5184630112502402dc7253495725095402430c248604f8a49082d14a2090249a9eb661e9eaa9525,
  0x824098c04482d40248c0240e401700264d040e114a5044b8223c3c351b,
  0x403140004a601001ba108120202109e2406160e800218821e5622261b,
  0x120011a80009a02143e3400011b00029882523e262614,
  0x18401100e4b6f3844192038433e5a3481522c02b06830a9a093c04a022001138c013e885481a01caa0c24341d522e509a12b063988c0080e385239d2c269523,
  0xf9cfc0fdcf9e0608,
  0x11ec100478a8046141a510081040a6a085c110046124447521c264018403066351f,
  0x12e86281ae84260708,
  0x609808008604c0c610960080c488840090041b14218c8a028a208116604402904b189e461c,
  0x28001c401204c180033522200010314018032047058e0c318030002293380734214c159811ab31dbaa6561e,
  0x60020402acdbc00d7025a01ac00a808019d81954b0f8615018274b411a80f7042a3c30020220a002a6100d0f88ab19ae087c8558c55182a3c3003b1b42b03e52587200e9624,
  0x25c225844b25c409c4d12850804e2246c17ab0252dea2b3c05e46e210e202f10b3823813400af01128225204a9894038844b089602f0325849751c430e051c229622,
  0xc14110885a8e1ed65a40c30d280e0edd808acc76444481097c74351a,
  0x142c00a400a565056d0d590924f023248404a4e4558024cae000a003a8926351e,
  0x48600a53011a40a2100b1482511098d70272310546c1bd80ce2551398cb0112b505c387011da24522
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_78 : Infeasible signs 6 parity (traceBox 9 0x2ef57aa2d902c6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101171100000010077010107100007170107100111000007110701777077 0xbcbbbbbccccccbccbbcbcbcb5ccccbbbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x58a30524bcc822b1c318f8a1018231354ad9553b0f040175a5b
    #[
  0x7247a191f58058010a10b00f5242c190a55902642c5838586c8c27a909b090a042c8a7242c182a9216416025a0486c378664154e31646054064397a0058a3d40c89858f8584109ca526,
  0x55011b3bd4d1b0550d08512c24b212e2841aa4a970210c4b10948380897812646e16748e04cf033ccf539780383cb924b0b3cc4ba04bc951f,
  0x824281c00020300e208301121008583a090a0340008bc2714,
  0x984a43b329c60d211194017f1123cdcc292bc932a571a6da64516,
  0x1c2214608400c9018d1c600c5586718030432040284a84e89d10820144190114618f90b2561a,
  0x1002034028891d8084600a1002080d288304c18431081048680203800803800280a1543c061820010284410c050020870e25624,
  0x10c07501d4021208447528c80534aa0773425ddfa61d405329d422110c80537084c2129d65c7036cb513fe8a53110ec321040053610c6750589453f0c9e9523,
  0x6a6b08fa6407d3238fa64a8ffa187d30c2bd11a8b08a385608e15810d2d3b0838cf42350af44e064200fa64a516040c850a3e996402a0e3856552f1c06a6b2d7a3cf8a6111f4c8012c7e81909e258e19458003e9938963a212c7204b1cc3e99612c78b1524,
  0x20e86a818c88640708,
  0x18288cc20486aa0708,
  0x409004d5089c47081381a9421508bc2c2a03b01482080896047c210009e64018e4b0451e,
  0x410011410410213ca00800820065a09c210a425481802060e03c8a3618
]
    (by decide +kernel) (by decide +kernel)

theorem part_79 : Infeasible signs 6 parity (traceBox 6 0x190ac6664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100001170107100111080007110701177077 0xbcbbbbbccccccbccbbcbcbcb5ccccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0x3260b9635354a9542bd6ea98d4b4548895ea06ca7927af30896c028b2070d2d130aa5b39652a51278624af576844b64070c14da442950cbb4225b69e095eb675d60145abb
    #[
  0x446919e3488d9e0708,
  0xbb2be8bb2bba0608,
  0x3850eb03830e9e0708,
  0x220c222e1a101b1a0808,
  0x40310b23840e9a0708,
  0x1360172e5d496803351718160c,
  0x10c4cd010b5c4845cccb01126c32e52107a61614,
  0x8680ac00682c80708,
  0x3840eac3840e9e0708,
  0xbaabf4baabbc0608,
  0x1801100018009c0808,
  0x8680aa08680ca0708,
  0x1a0c1a2e221023120808,
  0x2105064b0bd068621a244b9e0610,
  0xbd8ba8bd8bb00608,
  0x41a010c001a04980808,
  0x44291ac44291980708,
  0xba01a0ba1580ba11a0ba03a0610,
  0x188998106849a808648088d9206a4841d8486009ab632322617,
  0x88039822ea4e68839802ea3c0610,
  0x96030680a1012a00018692868684e8002c85aa022b013a2617,
  0x40b8e5e4238e1e0708,
  0xd046d0084707db8caa929682561ccc940c07070c4cc254226e70351a,
  0x241b14062c319ac0231918086310a08154e671a99ca208aa78c0680919818451b,
  0x2a0e1238120e2b120808,
  0x34311ae34411980708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_80 : Infeasible signs 6 parity (traceBox 9 0x2bc52cc81b22c7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107700001170107100111000007110701177077 0xbcbbbbbcc6cccbccbbcbcbcbbcccc5bbcb6bbccbbbc6cccb5bcbcbbbbcbb 0x0
    #[
  0x168298096807a0708
]
    (by decide +kernel) (by decide +kernel)

theorem part_81 : Infeasible signs 6 parity (traceBox 10 0x1292bd52cc81b22c7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107700007170107100111000007110701177077 0xbcbbbbbcc6cccbccbb4bcbcbbccccbbbcb6bbccbbbc6cccb5bcbcbbbbcbb 0x80275
    #[
  0x412030000001050081024028a036c9148ccd296040005200090045843028a0104da4c200038002a3623,
  0x10121ac030a01a0ea100c2690ee10122023e0281040120852042020a23818001060d044461c
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_82 : Infeasible signs 6 parity (traceBox 10 0x129abd52cc81b22c7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077610107700007170107100111000007110701177077 0xbcbbbbbcc6cccbccbbcbcbcbbccccbbbcb6bbccbbbc6cccb5bcbcbbbbcbb 0x3a70d977b44cac968b05dab921ac4b6a975b4f5093d32f148a3512057679769c51a6932a411ca2cc1663a5091052ac74728b182952aef1098c326767e1132ab50401209a7
    #[
  0xc54042804540d000808,
  0x1a0f55454ea340608,
  0x10a2469717f00851234b8bf4160e,
  0x38e01c3b607838e01c3b60700610,
  0x1dc25f803b066e197c13b882f02a0244c45380771846191c017982314ee194c04d848f14ee017c46b80a7008e69dc80b8077188e7bbc04d8c2f19c6082c0959c53344699ac071f49626,
  0xa2499a8c05e38023499a8a01f341610,
  0x10e7094c0036800242170043184706024040600110e4094821294118cc97006044080c876551d,
  0x446919e3488d9e0708,
  0x4cc4d8004400801445723dec12a4a65875421cc23106865a18d410f586846c811c8473820e4730d429026c8f72002003e511d50f3caa03520f8e90b14749523,
  0x1ae11dc5f0042f120e023c06b882f0dde28bc617902f44ee041c4178c5f0c5e797c42fac7700ee2e000178d6804ee517c01792bf1d7e60bc32f8568002e00bca17dc9623,
  0x700611394448d3878068d39834cc361514,
  0x20386ce20386ce0708,
  0xcd11f022b2830a95051005d00dd6f93b800ae3aa140b0110c4408600311094a2b5860e8f038047ca84843d0431cda0d2840551bc0182b5010c3974c31215c67013b7ee62816a9528,
  0x784e1a8482a8341584a189a07810001028280aa89888131ea18818319000d00649048900aa5200632644621,
  0x19872019480650663c83f71e0610,
  0x3618162e0624270e0808,
  0x2422724222901918442935415981900325298c72404e1868a0ac61e8057488a315ce110069985607d4a7f04712bc62324204046951067022408bc7af20e62558a522,
  0x3843084204002d294e640461209e250aa21100080064188107104d0012112900980c400c00083a2411e5521,
  0x90226c42c002160018e58a91a94cbc7100c9efb07c2518,
  0x41a011c001a04980808,
  0x85c120300944ca156da04ec070828d602070886f2090580840990385f87b3e00826451e,
  0xe3903536808614e5010a53254112474290884af6342408310ca104009980330d26188a03a060d8e65520,
  0x1101a280110c90162001022344a4ac060010006001052d1c642c0296500a31d0492104e32402e4561c,
  0x6108301480a028ce054c0130d2020260197040960201e61981611154008001024608ac0139c4b1aa4620,
  0x11a01000298403e864010222000200a2c3b02c001000282a908aa020623000a3080601a02f8a6620e64621,
  0x1e08f039002c11a0218c7005e68f01c8aa941a189040803408213b02f401c04c0a890280580380924940270e24685202de761e,
  0x10cc0424002ca180c818c455411285a054241646540250040484c8a55607104018e5cc1833da10d3c2074482c00a0857ec247521,
  0x14a010a80c1dc1e24a00cda2b4080dd432842b8800c2e48663518,
  0x22dc4573008689c70e4b00f420008b72f5b5c03450297fa60d9fb9250e55657d01a2854345041e84561a27b97fa4e68a1097fa4bab3e008b8161a2753f36c29439288b81845c0215cc07657d0845bf822e03022de7151f,
  0x1820311a814d00100801f21100cc5a004188d4f600021ace60178b03618
]
    (by decide +kernel) (by decide +kernel)

theorem part_83 : Infeasible signs 6 parity (traceBox 9 0x2bc52ec81b22c7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107700001170107100111000007710701177077 0xbcbbbbbcc6cccbccbbcbcbcbbcccc5bbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x0
    #[
  0x168298096807a0708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_84 : Infeasible signs 6 parity (traceBox 10 0x14a2bd52ec81b22c7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107700007170107100111000007710701177077 0xbcbbbbbcc6cccbccbbcbcbcbbccccbbbcb6bbccbbbc6cccbb5cbcbbbbcbb 0x1c34615a9657651529220aa5468e45ad9c62371499c421f0c8ac226504a2c0263
    #[
  0x8080140008250086805a08680da0710,
  0x446919e3488d9e0708,
  0xa180010108f008608881a8008250c03824c8039c138e20801101300710c38a34841240a844124561c,
  0x102700030a021120831d2902700030a021120831d261618,
  0x6bc4de10ec27643780fc18ec25818ec6b230ec07679d986700b0cde0300c1d01612b2b8ec43b23f00ed03b400e6a50e850301acf39636b2025007688efe9523,
  0x1a286111700422e0538acc022e019a284268a13b8acc045c0315cc0a45c05045bd045c009e8441059331a2840116f31a285622e0595cc1a68a1308b8010593008b80c7a1139e84408b816917000f423b845bd9059331170307a11208b8271522,
  0x584c100024f8001d8000002008cc409106180200002000aae89004049b2010002584389020eba6461f,
  0x4601dc04601d60708,
  0x4ae21e8236adb8015611e8030844900c2715463080555830e1b486785256a4aa528805ad2570c214f9a6e5c6138f49186630c41800f431eb4a51e,
  0x114041a8237801182311106845980181431081c841a8a0aa20a86988245140a860d006492b80806103304b81c0a80af025b9a1182690c180c23d40d0423801392258a50887494161ea624,
  0x81302011804188600684009009548460a0922104018043180020200c7a8600cd0e2907000e4461e,
  0xa2b202280024690822c301910a01672035000096980c46d200d644031607a26451c,
  0x602308022004c21002000014310641dc2289016601200cb5047386518d1085012014e280f3440305194514000934e25622,
  0x134096b30ac64d00e5041f106c81788079c27905c201c48a0036f14b11380038866194a074821b306e011a113800fac6600bc62b542714a500ad1294027141fc05c019a4a524,
  0x9c3cb8b0ec404e1e5c58766160e
]
    (by decide +kernel) (by decide +kernel)

theorem part_85 : Infeasible signs 6 parity (traceBox 10 0x14aabd52ec81b22c7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107700007170107100111000007770701177077 0xbcbbbbbcc6cccbccbbcbcbcbbccccbbbcb6bbccbbbc6cccbbbcbcbbbbcbb 0x8901e55270d2a969e60b2a75da51789243e4072a548a31338a4b621158608aec12655a20145bb9
    #[
  0x446919e3488d9e0708,
  0x90020204484d04210c2584108a384108e30c24807080008a20022a83052420108423e4388991a2702310a15e5620,
  0x8c801802d60a180030823088e8807a06180230904f0005803086248c490c0c04308e12004f001e0012001804618c18220c1618281e00ee9b010c0c120580989aab0e1808184e0c34a624,
  0x16865002e7e01740407fe18c744104ba02088b8025d01015cc50c2e7e09d104822e00022e004ba02382e7c00b9fa422e0002e7e11170080b9f800b9f4c45c001170062e808268a1045d004917008e88380173f43450c505cfc268a122ba02185d00a8ba0270b9f8f1624,
  0xa90000284441212860828290088140204440c0484c8262618,
  0x138026e09106110b370270233c167926704882b3d6198ae1042022f81198056115b088881981a018ac30882d01a7919c2011063c8c10006600884080abe1cf2b840708269624,
  0x882909200170444200231004a00228441a0740238800e208708a86100dc70451b,
  0x1a40640240b0a54008efca8ae25630a30630a3c0b0014e30430c308f3488198070c3c0090fc825230e30a56c488be8644fc02747522,
  0x1b008c01b008c0708,
  0x1e00022290041806e108100f8ec1916a380e60116e030401cc504300c3180c298e603080490eac9022fc264622,
  0x41a011c001a04980808,
  0x1040b010c8c860204a7008a0f040a0002800230880d110a82801088dc0828bc261f,
  0x15a16f1c20142c1600d9ca200a3c4d0898445440804b31178c4e08cc0d002f74e101e04063499167015121318f443d80cca13291d02a03b9213e1a3c9522,
  0xc140a4030ee2b902a003208920120c032d42078166d844500403920c4804221ae638a6461c,
  0x34c9c46219f88c4e311b9ca404604c8058080788c4a0a0b811264517,
  0x1820110020200815c021080000cd6809aae80001a0218b800342619,
  0x1851009801ac0181a9f829e04000c809a90000a00ba380183302619,
  0x6f92114fc2100f98012fa60610
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_86 : Infeasible signs 6 parity (traceBox 7 0xc85b22c7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107700001170107100111080007110701177077 0xbcbbbbbcc6cccbccbbcbcbcbbccccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0x68c2ed2caa4a12203979b45182932aaf6b621318657a11458248a012dabb
    #[
  0x3850eb03830e9e0708,
  0x4440dae4430d9e0708,
  0x446919e3488d9e0708,
  0x460d08ace105813591361051c08a862e1612,
  0x400120604061a2e220e1a611b9e170e,
  0xaa0d20aa0c40aa0d20aa0b00610,
  0xbd2bc8bd2bb60608,
  0x2480025a585124081364e0cd1e811c85469206842da1012d2c1ac7e021240805fd4305b4202c7e001240845fd4249b26004900009201508ac30920600a44436464904903041b60305b4001ff11e291120db086911c810920022da10eac8040920451ff10551b0182da0504900616d0e71627,
  0x3418011008329046000470044c1912b1896108480000400000850445381a1005a10868000c40090716c3c0a9345524,
  0x34311ae34411980708,
  0x40210ac40410980708,
  0x2210222e1a0c1b1c0808,
  0x3c38b4102012c43c2074ac5003827908383aa03cc02d28f001d403810210b582d00b4c8811e415e49e401d3220479103953f0039a0e00b4e2d11e5a0e329dcf315f285acd3801d3076a952a,
  0x140c0111901094421940930551b8042011a818844e84c05052001c4f7104ad99205874551c
]
    (by decide +kernel) (by decide +kernel)

theorem part_87 : Infeasible signs 6 parity (traceBox 6 0x1b2ac7664ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100800010077010107700001170107100111000007110701177077 0xbcbbbbbccccccbccbbcbcbcbbccccbbbcb6bbccbbbcccccbbbcbcbbbbcbb 0x3860a5dad1442d10ca2c2026d20190af3
    #[
  0x4681d804681da0708,
  0x4ea5026003224952890880f100cd185c6872420c822c2519,
  0x42c05a5281347203126242320610,
  0x446919e3488d9e0708,
  0x82e1430042e19240808,
  0x16384081c6ca061810d28287c71254486fc1614,
  0x4410148038c031898d00190084c10846010c666b040886e129c2240460114a00a0a039d80004a0383e608a25523,
  0x1c387cc1c387ae0708
]
    (by decide +kernel) (by decide +kernel)
end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mutual
theorem part_88 : Infeasible signs 6 parity (traceBox 5 0x312666ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100001170187100111000007110701177077 0xbcbbbbbccccccbccbbcbcbcbbccccbbbcbcbbccbbbcccccbbb6bcbbbbcbb 0xb15285529920a444c8502f13c96d5ab4138a2cd1867e58a2a50c99d6e92203860a5ba2175864ce10131f48a0121aaf6ced6579aef
    #[
  0xf63de4acf3a04a0cfc406261474a810bd8a0c026dae9119dc2669342cf08cc40c086409b5134233286468e123880c99d008e1618c8103080192b3e05a033fa9524,
  0x382e9a30e758390e9608abae0610,
  0x141ab69312c3c0608,
  0x3803c400e75280c04630035e0610,
  0x114105107e4010c94845001451f8c044250c1614,
  0xcc3280cc0cc90e2ab15431c0728e5c460cc360e5c480cc319f1d8a3fd31c16c02264b29987c0b919084c94a3ca289b20440cc352cadcc165618330ce0cc380661c2893a40330c6ec2981b20420cc321cb8c06c8102d7a04cf70333dc0e297c8a64bca86093b3dc1f1526,
  0x42184e6e428ac710505a42405a3a4cc00cce2ec4404048c24a201c5e351c,
  0x9002b2011007a0708,
  0x3ae3863ae3da3ae3863ae3aa0610,
  0x7e9cb729f77c9d2789ea0510,
  0xcb04ed4036f7a88cda931da8012ee1514,
  0x141924a5e007c0f32a780890c20a0a10526be1ef001f005005422f821f30d1d67b87d014187c21f205101446c5414634ca1402f80f3122409328fce5480d011202f88f308d2a9528,
  0x35c48e1f821585081ae421e430b06c90ab804070f9ac71300790c8f0c61d089c4b2e618055c2138018055c63bdb002b09b3cc608d736a0ecb180ac080d73180810215854056146035c009eb4404081b39e436d331825a4c02b01886820f82c080d7007b1303c318af78002ebe0c52b9810a5001228380812b152c,
  0x294a1c212ac648cc1440acaa0610,
  0x1e0208c44046002c46840c4e5b00205e42005c90cc220c44035aa31a1e351e,
  0x12874e2ca6abe0608,
  0x12f8d8051ac630260282a160c,
  0x9339786010868c61d0e430029e000a0007c003851e2518,
  0xd24b76c28a3e0608,
  0x948092094807a0708,
  0x861002084d90c904aa88708640a021892a0710208a108e500408455809186104b210111630c1608540c010602c5621,
  0x108e060d559c8400805f3a160c,
  0x12874e6aa6cba0608
]
    (by decide +kernel) (by decide +kernel)

theorem part_89 : Infeasible signs 6 parity (traceBox 6 0x182313666ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100001170187100111000007118701177077 0xbcbbbbbccccccbccbbcbcbcbbccccbbbcbcbbccbbbcccccbbbcbcbbbb6bb 0x893321449190a95448190aed3c70d1858ed6cb22d52a5091056a39a5b21182957ad15de21348608a2c1006c2b1d52bb9
    #[
  0x140e8a008800828300cda22674c041059593472e30101416262f90c848d2331f9e451d,
  0x144e283b60380171a307b054401261f44d1ff5c1e2518,
  0x8d28a66da6de0608,
  0x8084000a060e12cc14064412809a2126000b8606121a4660001206050aa4465e3520,
  0xc0008103041060a07084c0122c20e267d19f1e1616,
  0x3a0c5a010c6e20cb020a0014016401483e22080e2035e80a1b458cc089c3a900c8b263a9062c412546569ad0ffa3b8ee21814e27182a76b0abc10aa02940a20e0e9525,
  0x6e04360614007c0400cf731481890729011c0d240124002063f3694104405b803600da8adc1020af70d4840b4312010515485aec11f905221ca2890d2b56bb3c483b80277189625,
  0xd14220fda42ab363260c0232ba031250032ba30fda5a0656311700632ba084c148526f31e1ec413056c2954039112bc3dce58c660cae88260b2b77c40526f5149bc2eaa00149bc8260b1149bc01305987ed040cae22476401305784c15c526f1d59b6645c0184c146a4df196319f1528,
  0xb14e6291410b440b145c20b8f1700b8b8b8188830b40169c8a1b6e250c616845c90b932840450c5c0286722800b2c2dda2a83f9d38082da0b872e1ea520,
  0x482428006088200a8c0580a000c460004008802a48842a864228500a1000326059204308e608802201e01996c028c4625,
  0xc60c3ab64b1e0608,
  0x1620558260094a0708,
  0x18a0602820147884001714698e6836085062c55019c9a3284100354f2083700400620dc302768a51da116614a6520,
  0x3fd03a1821a004271d48367aed00080808358582516,
  0x5e197661c9875e0708,
  0x1c641c403801c4a5e10497419894625192de97025c12e433c83858e06120b8a8a92718625984847124b86121a1185e00942385a104a9233c31b004ae712210e9524,
  0x400420c0cd838400110164cb8280b2003721614,
  0x12203402217202213012203a0610,
  0x10208100901c28000027430a0020c546408400299321618,
  0x1021000a644c28008315570a000009c1408204024261618
]
    (by decide +kernel) (by decide +kernel)

theorem part_90 : Infeasible signs 6 parity (traceBox 6 0x182b13666ae56bad5 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101111100000010077010107100001170187100111000007118701177877 0xbcbbbbbccccccbccbbcbcbcbbccccbbbcbcbbccbbbcccccbbbcbcbbbbcbb 0x1c34e94c2972cc8ca2a5244179a751ca9c60a45a21b18608d6c131f5de0120af1
    #[
  0x1ca07a65c1174c0708,
  0x3e43e8bc4bcc0608,
  0x39074e4903ae3f48003ee10081abcc1514,
  0x8d86da6d48ba0608,
  0xe2e0e280e2e0f1a0808,
  0x8b9a68b9a783d8783d8c0510,
  0xbb93d43b9b8a0608,
  0x42800e4800002080129a1b0061380880048280104004008000142006a780900221c3004c25202421a611c6190031ac098288010f108231c339e562a,
  0x1b89bc43e83ba0608,
  0x13a93c4bc8baa0608,
  0xdc6dbb1b719e0608,
  0x13b4bb7bb83ba0608,
  0xc060ce4a48840c604004016c410c4024805040985ca3065a90400d064c0cd8351f,
  0x13b8bb7bb43bc0608,
  0x11a38a21a684d882ac01a6d839a02a6581516
]
    (by decide +kernel) (by decide +kernel)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infeasible : Infeasible signs 6 parity bounds :=
  (split_infeasible 42 (-1) (by decide) (split_infeasible 14 (0) (by decide) (split_infeasible 23 (-1) (by decide) (split_infeasible 57 (-1) (by decide) (split_infeasible 6 (-1) (by decide) (transportCertifiedBox part_0 (by decide +kernel)) (split_infeasible 40 (-1) (by decide) (transportCertifiedBox part_1 (by decide +kernel)) (split_infeasible 27 (0) (by decide) (split_infeasible 48 (0) (by decide) (transportCertifiedBox part_2 (by decide +kernel)) (transportCertifiedBox part_3 (by decide +kernel))) (transportCertifiedBox part_4 (by decide +kernel))))) (split_infeasible 40 (-1) (by decide) (transportCertifiedBox part_5 (by decide +kernel)) (split_infeasible 6 (-1) (by decide) (transportCertifiedBox part_6 (by decide +kernel)) (split_infeasible 25 (0) (by decide) (split_infeasible 7 (0) (by decide) (split_infeasible 48 (0) (by decide) (transportCertifiedBox part_7 (by decide +kernel)) (transportCertifiedBox part_8 (by decide +kernel))) (transportCertifiedBox part_9 (by decide +kernel))) (split_infeasible 38 (-1) (by decide) (transportCertifiedBox part_10 (by decide +kernel)) (transportCertifiedBox part_11 (by decide +kernel))))))) (split_infeasible 52 (-2) (by decide) (transportCertifiedBox part_12 (by decide +kernel)) (split_infeasible 20 (-1) (by decide) (split_infeasible 40 (-1) (by decide) (transportCertifiedBox part_13 (by decide +kernel)) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_14 (by decide +kernel)) (split_infeasible 48 (0) (by decide) (transportCertifiedBox part_15 (by decide +kernel)) (transportCertifiedBox part_16 (by decide +kernel))))) (split_infeasible 50 (-2) (by decide) (transportCertifiedBox part_17 (by decide +kernel)) (split_infeasible 46 (-1) (by decide) (split_infeasible 21 (-2) (by decide) (transportCertifiedBox part_18 (by decide +kernel)) (split_infeasible 47 (-2) (by decide) (transportCertifiedBox part_19 (by decide +kernel)) (split_infeasible 33 (0) (by decide) (split_infeasible 16 (0) (by decide) (split_infeasible 13 (-2) (by decide) (transportCertifiedBox part_20 (by decide +kernel)) (split_infeasible 40 (-1) (by decide) (transportCertifiedBox part_21 (by decide +kernel)) (split_infeasible 35 (-1) (by decide) (transportCertifiedBox part_22 (by decide +kernel)) (transportCertifiedBox part_23 (by decide +kernel))))) (transportCertifiedBox part_24 (by decide +kernel))) (transportCertifiedBox part_25 (by decide +kernel))))) (split_infeasible 47 (-2) (by decide) (transportCertifiedBox part_26 (by decide +kernel)) (split_infeasible 16 (0) (by decide) (split_infeasible 41 (-2) (by decide) (transportCertifiedBox part_27 (by decide +kernel)) (split_infeasible 29 (-1) (by decide) (transportCertifiedBox part_28 (by decide +kernel)) (transportCertifiedBox part_29 (by decide +kernel)))) (transportCertifiedBox part_30 (by decide +kernel))))))))) (split_infeasible 59 (-1) (by decide) (split_infeasible 9 (0) (by decide) (split_infeasible 20 (-1) (by decide) (split_infeasible 53 (-1) (by decide) (transportCertifiedBox part_31 (by decide +kernel)) (transportCertifiedBox part_32 (by decide +kernel))) (transportCertifiedBox part_33 (by decide +kernel))) (split_infeasible 28 (-1) (by decide) (transportCertifiedBox part_34 (by decide +kernel)) (transportCertifiedBox part_35 (by decide +kernel)))) (split_infeasible 9 (0) (by decide) (split_infeasible 57 (-1) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_36 (by decide +kernel)) (transportCertifiedBox part_37 (by decide +kernel))) (transportCertifiedBox part_38 (by decide +kernel))) (transportCertifiedBox part_39 (by decide +kernel))))) (split_infeasible 43 (-1) (by decide) (split_infeasible 11 (-1) (by decide) (split_infeasible 48 (0) (by decide) (split_infeasible 28 (-1) (by decide) (transportCertifiedBox part_40 (by decide +kernel)) (split_infeasible 9 (-2) (by decide) (transportCertifiedBox part_41 (by decide +kernel)) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_42 (by decide +kernel)) (split_infeasible 27 (-2) (by decide) (transportCertifiedBox part_43 (by decide +kernel)) (split_infeasible 23 (-1) (by decide) (split_infeasible 2 (0) (by decide) (transportCertifiedBox part_44 (by decide +kernel)) (transportCertifiedBox part_45 (by decide +kernel))) (split_infeasible 51 (-2) (by decide) (transportCertifiedBox part_46 (by decide +kernel)) (split_infeasible 2 (0) (by decide) (transportCertifiedBox part_47 (by decide +kernel)) (transportCertifiedBox part_48 (by decide +kernel))))))))) (split_infeasible 14 (0) (by decide) (transportCertifiedBox part_49 (by decide +kernel)) (transportCertifiedBox part_50 (by decide +kernel)))) (split_infeasible 25 (0) (by decide) (split_infeasible 57 (-1) (by decide) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_51 (by decide +kernel)) (split_infeasible 34 (0) (by decide) (split_infeasible 18 (-1) (by decide) (transportCertifiedBox part_52 (by decide +kernel)) (split_infeasible 26 (-1) (by decide) (transportCertifiedBox part_53 (by decide +kernel)) (transportCertifiedBox part_54 (by decide +kernel)))) (transportCertifiedBox part_55 (by decide +kernel)))) (split_infeasible 28 (-1) (by decide) (transportCertifiedBox part_56 (by decide +kernel)) (split_infeasible 34 (-2) (by decide) (transportCertifiedBox part_57 (by decide +kernel)) (split_infeasible 52 (0) (by decide) (split_infeasible 14 (0) (by decide) (transportCertifiedBox part_58 (by decide +kernel)) (transportCertifiedBox part_59 (by decide +kernel))) (transportCertifiedBox part_60 (by decide +kernel)))))) (split_infeasible 14 (0) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_61 (by decide +kernel)) (split_infeasible 26 (-1) (by decide) (transportCertifiedBox part_62 (by decide +kernel)) (transportCertifiedBox part_63 (by decide +kernel)))) (transportCertifiedBox part_64 (by decide +kernel))))) (split_infeasible 28 (-1) (by decide) (split_infeasible 53 (-1) (by decide) (split_infeasible 54 (-3) (by decide) (transportCertifiedBox part_65 (by decide +kernel)) (split_infeasible 2 (-2) (by decide) (transportCertifiedBox part_66 (by decide +kernel)) (split_infeasible 13 (-2) (by decide) (transportCertifiedBox part_67 (by decide +kernel)) (split_infeasible 10 (-1) (by decide) (transportCertifiedBox part_68 (by decide +kernel)) (transportCertifiedBox part_69 (by decide +kernel)))))) (transportCertifiedBox part_70 (by decide +kernel))) (split_infeasible 25 (0) (by decide) (split_infeasible 35 (-1) (by decide) (split_infeasible 16 (0) (by decide) (split_infeasible 5 (-1) (by decide) (transportCertifiedBox part_71 (by decide +kernel)) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_72 (by decide +kernel)) (split_infeasible 55 (-1) (by decide) (split_infeasible 19 (-3) (by decide) (transportCertifiedBox part_73 (by decide +kernel)) (split_infeasible 49 (-2) (by decide) (transportCertifiedBox part_74 (by decide +kernel)) (split_infeasible 41 (-2) (by decide) (transportCertifiedBox part_75 (by decide +kernel)) (split_infeasible 57 (-1) (by decide) (transportCertifiedBox part_76 (by decide +kernel)) (transportCertifiedBox part_77 (by decide +kernel)))))) (transportCertifiedBox part_78 (by decide +kernel))))) (transportCertifiedBox part_79 (by decide +kernel))) (split_infeasible 50 (0) (by decide) (split_infeasible 16 (0) (by decide) (split_infeasible 11 (-1) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_80 (by decide +kernel)) (split_infeasible 41 (-2) (by decide) (transportCertifiedBox part_81 (by decide +kernel)) (transportCertifiedBox part_82 (by decide +kernel)))) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_83 (by decide +kernel)) (split_infeasible 10 (-1) (by decide) (transportCertifiedBox part_84 (by decide +kernel)) (transportCertifiedBox part_85 (by decide +kernel))))) (transportCertifiedBox part_86 (by decide +kernel))) (transportCertifiedBox part_87 (by decide +kernel)))) (split_infeasible 9 (0) (by decide) (transportCertifiedBox part_88 (by decide +kernel)) (split_infeasible 2 (0) (by decide) (transportCertifiedBox part_89 (by decide +kernel)) (transportCertifiedBox part_90 (by decide +kernel))))))))

end LightsOutBounds.N16.Wide

end

namespace LightsOutBridge.Walsh.Grid4
open OMA.S_oeis_a353071 LightsOutBounds.N4
open LightsOutSize (Family frozen_none frozen9 frozen29 degreeAt5 degreeAt10 degreeAt30
  Q4_lower repeated_walsh wide_certificate)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem family : Family 4 4 0 7 := by
  refine ⟨by decide, degreeAt5, frozen_none 4, Lower4.lower, ?_⟩
  intro n k j emb reps hk
  rw [← fixed_card]
  refine repeated_walsh (r := 16) (t := 1) emb reps hk (by decide) (by decide) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 0 (by rw [fixed_card]; decide)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c a ha => (active c a ha).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s i
    change maskSign (neg i) s.val = 1 ∨ maskSign (neg i) s.val = -1
    unfold maskSign
    split <;> simp
  · exact wide_certificate (box:=bounds) (parity:=parity)
      (by decide +kernel) (by decide +kernel) (infeasible)

end LightsOutBridge.Walsh.Grid4

namespace LightsOutBridge.Walsh.Grid9
open OMA.S_oeis_a353071 LightsOutBounds.N9
open LightsOutSize (Family frozen_none frozen9 frozen29 degreeAt5 degreeAt10 degreeAt30
  Q4_lower repeated_walsh wide_certificate)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem family : Family 9 8 1 37 := by
  refine ⟨by decide, degreeAt10, frozen9, Lower9.lower, ?_⟩
  intro n k j emb reps hk
  rw [← fixed_card]
  refine repeated_walsh (r := 256) (t := 1) emb reps hk (by decide) (by decide) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 6 (by rw [fixed_card]; decide)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c a ha => (active c a ha).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s i
    change maskSign (neg i) s.val = 1 ∨ maskSign (neg i) s.val = -1
    unfold maskSign
    split <;> simp
  · exact wide_certificate (box:=Wide.bounds) (parity:=parity)
      (by decide +kernel) (by decide +kernel) (Wide.infeasible_of_29 LightsOutBounds.N29.Wide.infeasible)

end LightsOutBridge.Walsh.Grid9

namespace LightsOutBridge.Walsh.Grid16
open OMA.S_oeis_a353071 LightsOutBounds.N16
open LightsOutSize (Family frozen_none frozen9 frozen29 degreeAt5 degreeAt10 degreeAt30
  Q4_lower repeated_walsh wide_certificate)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem family : Family 16 8 0 124 := by
  refine ⟨by decide, Q4_lower (by decide) (by decide), frozen_none 16, Lower16.lower, ?_⟩
  intro n k j emb reps hk
  rw [← fixed_card]
  refine repeated_walsh (r := 256) (t := 1) emb reps hk (by decide) (by decide) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 6 (by rw [fixed_card]; decide)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c a ha => (active c a ha).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s i
    change maskSign (neg i) s.val = 1 ∨ maskSign (neg i) s.val = -1
    unfold maskSign
    split <;> simp
  · exact wide_certificate (box:=Wide.bounds) (parity:=parity)
      (by decide +kernel) (by decide +kernel) (Wide.infeasible)

end LightsOutBridge.Walsh.Grid16

namespace LightsOutBridge.Walsh.Grid29
open OMA.S_oeis_a353071 LightsOutBounds.N29
open LightsOutSize (Family frozen_none frozen9 frozen29 degreeAt5 degreeAt10 degreeAt30
  Q4_lower repeated_walsh wide_certificate)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem family : Family 29 10 53 443 := by
  refine ⟨by decide, degreeAt30, frozen29, Lower29.lower, ?_⟩
  intro n k j emb reps hk
  rw [← fixed_card]
  refine repeated_walsh (r := 256) (t := 4) emb reps hk (by decide) (by decide) tag fixed
    (fun s u => splitBoard b e s.val u.val)
    (fun s u => split_quiet b e s.val u.val quiet_b quiet_e) signs 6 (by rw [fixed_card]; decide)
    (split_table b e neg tag fixed active fixed_data remaining)
    ?_ scalar_products.1 scalar_products.2 pin (fun i c => bitAt (b c) (shift i))
    (fun i => quiet_by_xor b quiet_b (shift i))
    (pin_table b neg tag pin shift (fun c a ha => (active c a ha).1) (by decide +kernel))
    m sizes marked (by decide +kernel) (by decide +kernel) ?_
  · intro s i
    change maskSign (neg i) s.val = 1 ∨ maskSign (neg i) s.val = -1
    unfold maskSign
    split <;> simp
  · exact wide_certificate (box:=Wide.bounds) (parity:=parity)
      (by decide +kernel) (by decide +kernel) (Wide.infeasible)

end LightsOutBridge.Walsh.Grid29

/-! # Reflection and the complete small-nullity formula -/

namespace LightsOutSize

open OMA.S_oeis_a353071 OMA.R_oeis_a353071_R1
open LightsOutBridge.Walsh

theorem scaling : H2 := by
  intro L d u k n table odd size dim
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at table
  rcases table with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact family5.extend (u:=20) (by decide) odd size dim
  · exact Grid4.family.extend (u:=16) (by decide) odd size dim
  · exact family11.extend (u:=112) (by decide) odd size dim
  · exact Grid9.family.extend (u:=80) (by decide) odd size dim
  · exact Grid16.family.extend (u:=256) (by decide) odd size dim
  · exact Grid29.family.extend (u:=788) (by decide) odd size dim

end LightsOutSize

theorem OMA.solution : OMA.R_oeis_a353071_R1.H2 :=
  LightsOutSize.scaling
