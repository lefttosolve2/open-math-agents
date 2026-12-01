import OMAStatements.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle

open OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle

private def givens : List Clue := [(10,0), (11,1), (13,2), (14,3), (15,4), (16,5), (17,6), (19,2), (20,3), (21,4), (23,5), (24,0), (25,7), (26,1), (29,0), (31,4), (32,7), (33,1), (35,5), (38,7), (39,5), (44,0), (46,1), (50,6), (52,4), (56,2), (57,6), (59,4), (61,1), (62,7), (64,7), (67,5), (69,6), (72,1), (74,6), (76,7), (77,2), (78,5), (79,0), (80,4)]

private def decode (digits : ℕ) (i : Cell) : Digit :=
  Fin.ofNat 9 (digits / 10^i.val % 10)

private def answer : Board := decode 405273681326851470718406253247630815063185742581742036170564328654328107832017564

private def alternative (i : Cell) : Board :=
  decode (match i.val with
    | 10 => 405278631326051478718436250247603815063815742581742063170584326654320187832167504
    | 11 => 405273681326158470718406235247630518063815742581742063170584326654321807832067154
    | 13 => 405278631236051874718436250847620513023815746561743082170564328654382107382107465
    | 14 => 405278631236051874718436250347680512082315746561742083170564328654823107823107465
    | 15 => 405273681826051473713486250347602815082135746561748032170564328658327104234810567
    | 16 => 405278631236051874718436250847603512023185746561742083170564328684327105352810467
    | 17 => 405273681286051473713486250347602815028135764561748032170564328854327106632810547
    | 19 => 405273681326158470718406253247630815063815724581742036170584362654327108832061547
    | 20 => 405273681286051374713486250847630512032815746561742038170564823654328107328107465
    | 21 => 405273681326851470718406253247630815063185742581742036170568324654327108832014567
    | 23 => 405278631236051874718436250847603512023185746561742083170864325654327108382510467
    | 24 => 405273681286051473713486250847630512032815764561742038178504326654328107320167845
    | 25 => 405278631326051874718436250847603512032185746561742083180564327654327108273810465
    | 26 => 405273681326851470718406235247630518063185742581742063870514326654328107132067854
    | 29 => 405273681236851074718406253847632510023185746561740832170564328654328107382017465
    | 31 => 405273681326851470718406253247630815083145762561782034170564328654328107832017546
    | 32 => 405273681286051473713486250347602815028135746561847032170564328654328107832710564
    | 33 => 405273681286150473713486250347602815021835746568741032170564328654328107832017564
    | 35 => 405273681286051473713486250547630812032815746861742035170564328654328107328107564
    | 38 => 405273681326851470718406253243680715067135842581742036170564328654328107832017564
    | 39 => 405273681826150473713486250347605812062831745581742036170564328654328107238017564
    | 44 => 405273681326851470718406253047632815283015764561748032170584326654327108832160547
    | 46 => 405273681236158470718406235347610852062835714581742063170584326654327108823061547
    | 50 => 405273681236851470718406253347062815082135764561748032170584326654327108823610547
    | 52 => 405278631326051874718436250287603415043815762561742083170584326654327108832160547
    | 56 => 405273681836051274712486530247630815063815742581742063170564328654328107328107456
    | 57 => 405273681236851470718460253347602815082135764561748032170584326654327108823016547
    | 59 => 405278631236451870718036245847602513023815764561743082170584326654327108382160457
    | 61 => 405273681216850473783416250347602815028135764561748032170584326654327108832061547
    | 62 => 405273681826051473317486250742630815063815742581742036170564328654328107238107564
    | 64 => 405278631236051847718436250847602513023815764561743082170584326654327108382160475
    | 67 => 405273681326081574718456230247630815063815742581742063170564328654328107832107456
    | 69 => 405273681862051473713486250247630815036815742581742036170564328654328107328107564
    | 72 => 405271683326850471718436250247603815063185742581742036170564328654328107832017564
    | 74 => 405273861286051473713486250847630512062815734531742086170564328654328107328107645
    | 76 => 405287631236051874718436250847603512023815746561742083170564328654328107382170465
    | 77 => 405872631326051874718436250247680513083215746561743082170564328654328107832107465
    | 78 => 408273651236051874715486230847630512023815746561742083170564328654328107382107465
    | 79 => 435270681206851473718436250347602815062185734581743062170564328654328107823017546
    | 80 => 305278641426153870718406235847630512032815764561742083170584326654327108283061457
    | _ => 0)

private inductive SearchCertificate
  | leaf
  | dead (i : Cell)
  | one (i : Cell) (d : Digit) (next : SearchCertificate)
  | split (i : Cell) (next : Digit → SearchCertificate)

private def compatible (L : List Clue) (i : Cell) (d : Digit) : Bool :=
  L.all fun c => !(peer i c.1 && d == c.2)

private def checked (target : Board) : SearchCertificate → List Clue → Bool
  | .leaf, L => (List.finRange 81).all fun i => decide ((i,target i) ∈ L)
  | .dead i, L => (List.finRange 9).all fun d => !compatible L i d
  | .one i d next, L =>
      (List.finRange 9).all (fun e => !compatible L i e || e == d) &&
        checked target next ((i,d) :: L)
  | .split i next, L => (List.finRange 9).all fun d =>
      !compatible L i d || checked target (next d) ((i,d) :: L)

private theorem compatible_of_solves (L : List Clue) (b : Board)
    (h : solves L b) (i : Cell) : compatible L i (b i) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have he := h.2 c hc
  cases hp : peer i c.1
  · simp
  · have hne : b i ≠ c.2 := by rw [← he]; exact h.1 i c.1 hp
    simp [hne]

private theorem add_actual (L : List Clue) (b : Board) (h : solves L b) (i : Cell) :
    solves ((i,b i) :: L) b := by
  refine ⟨h.1, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  · exact h.2 c hc

private theorem checked_sound (target b : Board) (tree : SearchCertificate) (L : List Clue)
    (hc : checked target tree L = true) (hb : solves L b) : b = target := by
  induction tree generalizing L with
  | leaf =>
    funext i
    have h := List.all_eq_true.mp hc i (by simp)
    exact hb.2 (i,target i) (of_decide_eq_true h)
  | dead i =>
    have h := List.all_eq_true.mp hc (b i) (by simp)
    simp [compatible_of_solves L b hb i] at h
  | one i d next ih =>
    rw [checked, Bool.and_eq_true_iff] at hc
    obtain ⟨hfirst,hnext⟩ := hc
    have h := List.all_eq_true.mp hfirst (b i) (by simp)
    have he : b i = d := by simpa [compatible_of_solves L b hb i] using h
    apply ih ((i,d)::L) hnext
    simpa only [← he] using add_actual L b hb i
  | split i next ih =>
    have h := List.all_eq_true.mp hc (b i) (by simp)
    apply ih (b i) ((i,b i)::L) _ (add_actual L b hb i)
    simpa only [compatible_of_solves L b hb i, Bool.not_true, Bool.false_or] using h

private def certificate : SearchCertificate :=
  .split 9 ![.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.one 12 8 (.one 22 6 (.one 18 8 (.one 75 3 (.one 30 2 (.one 48 0 (.one 66 1 (.one 3 7 (.one 73 8 (.one 65 4 (.one 2 5 (.one 47 8 (.one 49 3 (.one 53 2 (.one 45 5 (.one 51 7 (.split 0 ![.leaf,.leaf,.leaf,.leaf,.one 1 6 (.one 28 3 (.one 27 6 (.one 34 8 (.one 36 2 (.one 37 4 (.one 42 3 (.one 43 6 (.one 55 5 (.one 60 8 (.one 6 2 (.one 7 3 (.one 8 8 (.one 58 0 (.one 4 1 (.one 5 0 (.one 40 8 (.one 41 1 (.one 54 3 (.one 63 0 (.one 68 8 (.one 70 2 (.one 71 3 (.leaf))))))))))))))))))))))),.leaf,.one 1 4 (.one 27 3 (.one 28 6 (.dead 37))),.leaf,.leaf])))))))))))))))),.one 12 7 (.one 18 6 (.one 22 8 (.split 1 ![.leaf,.leaf,.leaf,.leaf,.one 2 5 (.one 0 7 (.one 47 8 (.one 65 4 (.split 3 ![.one 5 1 (.one 4 6 (.one 41 8 (.one 68 0 (.one 58 3 (.one 40 1 (.one 49 0 (.one 60 8 (.one 55 5 (.one 54 0 (.one 63 3 (.one 27 2 (.one 30 3 (.one 28 6 (.one 34 8 (.one 36 4 (.one 37 3 (.one 42 2 (.one 6 3 (.one 7 2 (.dead 70)))))))))))))))))))),.one 5 0 (.one 4 6 (.split 27 ![.leaf,.leaf,.split 28 ![.leaf,.leaf,.leaf,.one 30 8 (.one 34 6 (.one 36 4 (.one 37 6 (.one 41 1 (.one 40 3 (.one 45 5 (.one 49 0 (.dead 58)))))))),.leaf,.leaf,.one 37 3 (.one 36 4 (.one 40 1 (.one 41 8 (.one 30 3 (.one 34 8 (.one 42 2 (.one 43 6 (.one 45 5 (.one 49 0 (.one 48 2 (.one 53 3 (.one 51 7 (.one 58 3 (.one 54 0 (.one 60 8 (.one 6 3 (.one 7 2 (.one 8 8 (.one 55 5 (.one 63 3 (.dead 70))))))))))))))))))))),.leaf,.leaf],.one 28 6 (.dead 37),.leaf,.leaf,.leaf,.leaf,.leaf])),.leaf,.leaf,.leaf,.leaf,.leaf,.leaf,.leaf])))),.one 2 4 (.one 0 7 (.one 65 8 (.one 47 5 (.one 55 3 (.dead 73))))),.leaf,.leaf,.leaf])))]

private instance decidableValid (b : Board) : Decidable (valid b) := inferInstanceAs
  (Decidable (∀ i j : Cell, peer i j = true → b i ≠ b j))

private instance decidableAgrees (L : List Clue) (b : Board) : Decidable (agrees L b) := inferInstanceAs
  (Decidable (∀ c : Clue, c ∈ L → b c.1 = c.2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem baseFacts :
    givens.length = 40 ∧ (givens.map Prod.fst).Nodup ∧
    valid answer ∧ agrees givens answer ∧ checked answer certificate givens = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem deletionFacts :
    ∀ i : Cell, ∀ d : Digit, (i,d) ∈ givens →
      alternative i i ≠ d ∧ valid (alternative i) ∧ agrees (givens.erase (i,d)) (alternative i) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle.main := by
  obtain ⟨hlen, hn, hv, ha, hc⟩ := baseFacts
  refine ⟨givens, hlen, hn, ⟨answer, ⟨hv,ha⟩, fun b hb => checked_sound _ _ _ _ hc hb⟩, ?_⟩
  rintro ⟨i,d⟩ h
  obtain ⟨hne, hvalid, hagree⟩ := deletionFacts i d h
  refine ⟨answer, alternative i, ?_, ⟨hv,?_⟩, ⟨hvalid,hagree⟩⟩
  · intro e
    apply hne
    exact (congrFun e i).symm.trans (ha (i,d) h)
  · intro c hc'
    exact ha c (List.erase_subset hc')