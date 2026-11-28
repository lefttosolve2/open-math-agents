import OMAStatements.S_oeis_a165373
import Mathlib

namespace OMA.A165373Proof
open OMA.S_oeis_a165373

/- The list contains the reachable diagonal frontiers. The private tables
give exact short completion counts and coefficients of the two polynomials
for even and odd numbers of further free layers. All transitions and the
terminal boundary are verified below against the source counter. -/
private def nodes : Array ℕ := #[
  7, 11, 37, 38, 39, 42, 47, 56, 58, 59, 66, 71, 93, 94, 98,
  99, 107, 111, 137, 139, 147, 156, 159, 171, 199, 207, 211, 237, 238, 242,
  256, 258, 266, 293, 337, 356, 437, 456, 493, 499, 537, 556, 599, 637, 656,
  693, 737, 756, 811, 838, 839, 842, 847, 866, 871, 894, 898, 939, 947, 971,
  1038, 1042, 1066, 1237, 1256, 1293, 1299, 1337, 1356, 1399, 1437, 1456, 1493, 1537, 1556
]

private def inverse : Array ℕ := #[
  1354352856379562548400774776358608011287270860791516470941430372412086537932719191725933111826613798102475,
  270811813422082389151629270646849246440085354376384803607699192829155506549630047127539983353855431861707,
  1354368167134638257492580708169705104599727608435771056248035493083544429031974466075884707082858124207563,
  440612461721025672413914471950567022398355835455988062834174405555189349131364783025716379419849415386571,
  1354428316529568326201737314704784701743376265811547075862685510633242777031106664567859387281395393160651,
  1354428316529398679299338825591245738434160810562196749728311297213365362245586642573633339521788097521099,
  1354428316529569790321350884442687018032275099396441990223745459985864050981992322658317102752992899294667,
  1354428316529569790321350922422492287871987198327725073073379235858419021312097327600404657172577560749515,
  1354428316529569790321350886295360445829334226173577750362751985638183805632241347289638446879602973533643,
  709381830782211437018558793648396470792011001140228198361051095498299888018958751114529452202893233022411,
  1354428316529569790321350890000707301423452479727849270640765036942823314932739396552281135132823122011595,
  763135704594629478734186160352422998447872787057777595859782113203977967320534838019852998975261561251275,
  1354428316529569790321350892779717443119041169893552910849274825421302946908112933499263151322738233370059,
  1354428316529447568162770853257316181130682635638061984969759279683380852885136064722418857009788975506891,
  1354428316529569790321350895558727584814629860059256551057784613899782578883486470446245167512653344728523,
  1354428316529569790321350922422492287871987198327725073073379235858419021312097327600404657225354118882763,
  1354403163146234021795347002848001392543601568804878066986400434224527209285316541674181778073957696726475,
  1351768619637804023622481390952622818367061728115175408575112158672574011989157788456098948793928145626571,
  1354409724898409134719720568340592544939783647056915423421423028346522829591428096784937724071387742791115,
  1354428316529569790321350922422492287871987198327725073073376381363033609392335211028465758358226655700427,
  1354428316529569344719729320687170231472731152725922609618403495207899730417310385261004972572923674158539,
  1354428316529569790321350922422492287871987198327725073073379235858418953812238166647645486452047141332427,
  1354428316529569790321350922422492287871987198327725073073379235858419021312097327600404657348499421193675,
  1354428316529569790321350922422492287871987198327725073073379235858419021312097327600404657348499421193675,
  1354428316529569790321350911306451721089632437664910512239340081944500493410603179812476592588838975759819,
  1193166695092727146441688388499838930933460534963609277192706701864013283778138651906986211050441529288139,
  1354428316529569790321350915011798576683750691219182032517353133249140002711101229075119280842059124237771,
  1246920568905035188214593692955206962522148214460461895398179759012157011495449602222122537640675954058699,
  1354428316529569790321350917790808718379339381384885672725862921727619634686474766022101297031974235596235,
  1354428316529557568105492915505974677197856742058758764263017240240915204469401201312606077310670134765003,
  1354428316529569790321350920569818860074928071550589312934372710206099266661848302969083313221889346954699,
  1354428316529569790321350922422492287871987198327725073073379235858419021312097327600404657344101374682571
]

private def idx (s : ℕ) := (inverse.getD (s/50) 0 >>> (7*(s%50))) % 128
private def node (i : ℕ) := nodes.getD i 1600
private def good (s : ℕ) := idx s < 75 ∧ node (idx s) = s
private instance (s : ℕ) : Decidable (good s) := by unfold good; infer_instance

private def smallTable : Array (Array ℕ) := #[
  #[25, 25, 10, 17, 2, 3, 2, 10, 17, 2, 3, 2, 5, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 15, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 25, 17, 2, 3, 2, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 15, 15, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[88, 88, 20, 12, 6, 24, 4, 20, 12, 6, 24, 4, 9, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 88, 12, 6, 24, 4, 24, 4, 2, 0, 0, 0, 0, 0, 0, 0, 48, 48, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def small (k s : ℕ) : ℕ := (smallTable.getD k #[]).getD (idx s) 0

private def polyTable : Array (Array (Array ℚ)) := #[
  #[#[25, 66, (280/3), 48, (32/3)], #[88, (602/3), (544/3), (208/3), (32/3)]],
  #[#[25, 66, (280/3), 48, (32/3)], #[88, (602/3), (544/3), (208/3), (32/3)]],
  #[#[10, (82/3), 28, (32/3), 0], #[20, (190/3), 44, (32/3), 0]],
  #[#[17, 14, 4, 0, 0], #[12, 18, 4, 0, 0]],
  #[#[2, 4, 4, 0, 0], #[6, 8, 4, 0, 0]],
  #[#[3, 14, 4, 0, 0], #[24, 18, 4, 0, 0]],
  #[#[2, 4, 4, 0, 0], #[4, 8, 4, 0, 0]],
  #[#[10, (82/3), 28, (32/3), 0], #[20, (190/3), 44, (32/3), 0]],
  #[#[17, 14, 4, 0, 0], #[12, 18, 4, 0, 0]],
  #[#[2, 4, 4, 0, 0], #[6, 8, 4, 0, 0]],
  #[#[3, 14, 4, 0, 0], #[24, 18, 4, 0, 0]],
  #[#[2, 4, 4, 0, 0], #[4, 8, 4, 0, 0]],
  #[#[5, 4, 0, 0, 0], #[9, 4, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[2, 0, 0, 0, 0]],
  #[#[2, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[2, 4, 0, 0, 0], #[2, 4, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[15, (136/3), 36, (32/3), 0], #[48, (268/3), 52, (32/3), 0]],
  #[#[15, (136/3), 36, (32/3), 0], #[48, (268/3), 52, (32/3), 0]],
  #[#[7, 4, 0, 0, 0], #[9, 4, 0, 0, 0]],
  #[#[2, 4, 0, 0, 0], #[4, 4, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[25, 66, (280/3), 48, (32/3)], #[88, (602/3), (544/3), (208/3), (32/3)]],
  #[#[17, 14, 4, 0, 0], #[12, 18, 4, 0, 0]],
  #[#[2, 4, 4, 0, 0], #[6, 8, 4, 0, 0]],
  #[#[3, 14, 4, 0, 0], #[24, 18, 4, 0, 0]],
  #[#[2, 4, 4, 0, 0], #[4, 8, 4, 0, 0]],
  #[#[3, 14, 4, 0, 0], #[24, 18, 4, 0, 0]],
  #[#[2, 4, 4, 0, 0], #[4, 8, 4, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[2, 0, 0, 0, 0]],
  #[#[2, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[15, (136/3), 36, (32/3), 0], #[48, (268/3), 52, (32/3), 0]],
  #[#[15, (136/3), 36, (32/3), 0], #[48, (268/3), 52, (32/3), 0]],
  #[#[7, 4, 0, 0, 0], #[9, 4, 0, 0, 0]],
  #[#[2, 4, 0, 0, 0], #[4, 4, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0]]
]

private def coeff (p s j : ℕ) : ℚ := (((polyTable.getD (idx s) #[]).getD p #[]).getD j 0)

private def globalTable : Array ℚ := #[305, (1508/3), (1292/3), (448/3), (64/3)]
private def global (j : ℕ) : ℚ := globalTable.getD j 0

private def form (f : ℕ → ℚ) (x : ℚ) := f 0 + f 1*x + f 2*x^2 + f 3*x^3 + f 4*x^4

private def shift (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0 + f 1 + f 2 + f 3 + f 4
  | 1 => f 1 + 2*f 2 + 3*f 3 + 4*f 4
  | 2 => f 2 + 3*f 3 + 6*f 4
  | 3 => f 3 + 4*f 4
  | 4 => f 4
  | _ => 0

private def free (st : ℕ) := nextLayer st (colors,colors)
private def agg (xs : List ℕ) (f : ℕ → ℚ) := (xs.map f).sum

private theorem aggAdd (xs : List ℕ) (f g : ℕ → ℚ) :
    agg xs (fun t => f t+g t) = agg xs f + agg xs g := by
  induction xs with
  | nil => simp [agg]
  | cons a xs ih => simp only [agg, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

private theorem aggMul (xs : List ℕ) (f : ℕ → ℚ) (x : ℚ) :
    agg xs (fun t => f t*x) = agg xs f*x := by
  induction xs with
  | nil => simp [agg]
  | cons a xs ih => simp only [agg, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

private theorem aggForm (xs : List ℕ) (f : ℕ → ℕ → ℚ) (x : ℚ) :
    agg xs (fun t => form (f t) x) = form (fun j => agg xs (fun t => f t j)) x := by
  simp only [form,aggAdd,aggMul]

private theorem sumCongr {R : Type} [AddCommMonoid R] (xs : List ℕ) (f g : ℕ → R)
    (h : ∀ t ∈ xs, f t = g t) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun t ht => h t (by simp [ht]))]

private theorem sumCast (xs : List ℕ) (f : ℕ → ℕ) :
    (((xs.map f).sum : ℕ) : ℚ) = agg xs (fun t => (f t : ℚ)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [agg,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢; rw [ih]

private theorem formExt (f g : ℕ → ℚ) (h : ∀ j : Fin 5, f j.val = g j.val) (x : ℚ) : form f x = form g x := by
  unfold form
  have h0 : f 0 = g 0 := h ⟨0, by decide⟩
  have h1 : f 1 = g 1 := h ⟨1, by decide⟩
  have h2 : f 2 = g 2 := h ⟨2, by decide⟩
  have h3 : f 3 = g 3 := h ⟨3, by decide⟩
  have h4 : f 4 = g 4 := h ⟨4, by decide⟩
  rw [h0,h1,h2,h3,h4]

private theorem formZero (f : ℕ → ℚ) : form f 0 = f 0 := by simp [form]

private theorem formShift (f : ℕ → ℚ) (x : ℚ) : form (shift f) x = form f (x+1) := by
  simp only [form,shift]
  ring

private def correct (s : ℕ) : Prop :=
  (free s).all (fun t => decide (good t)) = true ∧
  finish s = small 0 s ∧
  (∀ j : Fin 0, ((free s).map (small j.val)).sum = small (j.val+1) s) ∧
  (small 0 s : ℚ) = coeff 0 s 0 ∧
  (∀ j : Fin 5, agg (free s) (fun t => coeff 0 t j.val) = coeff 1 s j.val) ∧
  (∀ j : Fin 5, agg (free s) (fun t => coeff 1 t j.val) = shift (coeff 0 s) j.val)

private instance (s : ℕ) : Decidable (correct s) := by unfold correct; infer_instance

private def checkedBlock (b : ℕ) := ∀ i : Fin 5, correct (node (5*b+i.val))
private instance (b : ℕ) : Decidable (checkedBlock b) := by unfold checkedBlock; infer_instance

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block0 : checkedBlock 0 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block1 : checkedBlock 1 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block2 : checkedBlock 2 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block3 : checkedBlock 3 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block4 : checkedBlock 4 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block5 : checkedBlock 5 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block6 : checkedBlock 6 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block7 : checkedBlock 7 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block8 : checkedBlock 8 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block9 : checkedBlock 9 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block10 : checkedBlock 10 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block11 : checkedBlock 11 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block12 : checkedBlock 12 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block13 : checkedBlock 13 := by decide +kernel

set_option maxRecDepth 1800 in
set_option maxHeartbeats 550000 in
private theorem block14 : checkedBlock 14 := by decide +kernel

private theorem tables (i : Fin 75) : correct (node i.val) := by
  have blocks (b : Fin 15) : checkedBlock b.val := by
    fin_cases b
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
  let b : Fin 15 := ⟨i.val/5, by have := i.isLt; omega⟩
  let j : Fin 5 := ⟨i.val%5, Nat.mod_lt _ (by decide)⟩
  have h := blocks b j
  have eqn : 5*b.val+j.val = i.val := by change 5*(i.val/5)+i.val%5 = i.val; omega
  exact Eq.mp (congrArg (fun x => correct (node x)) eqn) h

private theorem stateLookup (N : ℕ) (index : ℕ → ℕ) (label : ℕ → ℕ) (P : ℕ → Prop)
    (h : ∀ i : Fin N, P (label i.val)) (s : ℕ)
    (bound : index s < N) (reconstruct : label (index s) = s) : P s :=
  Eq.mp (congrArg P reconstruct) (h ⟨index s,bound⟩)

private theorem atState (s : ℕ) (hs : good s) : correct s :=
  stateLookup 75 idx node correct tables s hs.1 hs.2

private theorem closedStep (s : ℕ) (hs : good s) (t : ℕ) (ht : t ∈ free s) : good t :=
  of_decide_eq_true (List.all_eq_true.mp (atState s hs).1 t ht)

private theorem smallCorrect (j : ℕ) (hj : j ≤ 0) (s : ℕ) (hs : good s) : ways j s = small j s := by
  induction j generalizing s with
  | zero => exact (atState s hs).2.1
  | succ j ih =>
    change ((free s).map (ways j)).sum = _
    rw [sumCongr (free s) (ways j) (small j) (fun t ht => ih (by omega) t (closedStep s hs t ht))]
    exact (atState s hs).2.2.1 ⟨j,by omega⟩

private theorem prefixOk : starterStates.all (fun s => decide (good s)) = true := by decide +kernel
private theorem prefixGood (s : ℕ) (hs : s ∈ starterStates) : good s :=
  of_decide_eq_true (List.all_eq_true.mp prefixOk s hs)

private theorem globalData : ∀ j : Fin 5, agg starterStates (fun s => coeff 0 s j.val) = global j.val := by
  decide +kernel

private theorem nextPoly (m : ℕ) (p : ℕ) (x : ℚ)
    (ih : ∀ t, good t → (ways m t : ℚ) = form (coeff p t) x)
    (s : ℕ) (hs : good s) :
    (ways (m+1) s : ℚ) = form (fun j => agg (free s) (fun t => coeff p t j)) x := by
  change ((((free s).map (ways m)).sum : ℕ) : ℚ) = _
  rw [sumCast]
  calc
    _ = agg (free s) (fun t => form (coeff p t) x) :=
      sumCongr _ _ _ (fun t ht => ih t (closedStep s hs t ht))
    _ = _ := aggForm _ _ _

private theorem evenWays (k : ℕ) (s : ℕ) (hs : good s) :
    (ways (2*(k+0)) s : ℚ) = form (coeff 0 s) k := by
  induction k generalizing s with
  | zero =>
    rw [show 2*(0+0) = 0 by decide, smallCorrect _ (by decide) s hs]
    rw [Nat.cast_zero,formZero]
    exact (atState s hs).2.2.2.1
  | succ k ih =>
    have odd (t : ℕ) (ht : good t) : (ways (2*(k+0)+1) t : ℚ) = form (coeff 1 t) k := by
      rw [nextPoly _ 0 k ih t ht]
      exact formExt _ _ ((atState t ht).2.2.2.2.1) _
    rw [show 2*(k+1+0) = (2*(k+0)+1)+1 by omega, nextPoly _ 1 k odd s hs]
    calc
      _ = form (shift (coeff 0 s)) k := formExt _ _ ((atState s hs).2.2.2.2.2) _
      _ = _ := by push_cast; exact formShift _ _

private theorem after (k : ℕ) : (a (k+3) : ℚ) = form global k := by
  change (((starterStates.map (ways (2*(k+0)))).sum : ℕ) : ℚ) = _
  rw [sumCast]
  calc
    _ = agg starterStates (fun s => form (coeff 0 s) k) :=
      sumCongr _ _ _ (fun s hs => evenWays k s (prefixGood s hs))
    _ = _ := by rw [aggForm]; exact formExt _ _ globalData _

private theorem first0 : a 0 = 0 := rfl
private theorem first1 : a 1 = 0 := rfl
private theorem first2 : a 2 = 37 := by decide +kernel

private theorem initialByCast (value target : ℕ) (formula : ℚ)
    (h : (value : ℚ) = formula) (hc : formula = (target : ℚ)) : value = target := by
  exact_mod_cast h.trans hc

private theorem closed (n : ℕ) (hn : 2 < n) : (a n : ℚ) = (1107 - 1060*(n:ℚ) + 716*(n:ℚ)^2 - 320*(n:ℚ)^3 + 64*(n:ℚ)^4)/3 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  rw [after]
  norm_num [form,global,globalTable]
  ring

private theorem first3 : a 3 = 305 := by
  exact initialByCast _ _ _ (closed 3 (by decide)) (by norm_num)

private theorem first4 : a 4 = 1409 := by
  exact initialByCast _ _ _ (closed 4 (by decide)) (by norm_num)

private theorem first5 : a 5 = 4569 := by
  exact initialByCast _ _ _ (closed 5 (by decide)) (by norm_num)

private theorem first6 : a 6 = 11449 := by
  exact initialByCast _ _ _ (closed 6 (by decide)) (by norm_num)

private theorem first7 : a 7 = 24225 := by
  exact initialByCast _ _ _ (closed 7 (by decide)) (by norm_num)

private theorem first8 : a 8 = 45585 := by
  exact initialByCast _ _ _ (closed 8 (by decide)) (by norm_num)

private theorem recurrence (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℚ) = 5*a (n-1) - 10*a (n-2) + 10*a (n-3) - 5*a (n-4) + a (n-5) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+8 := ⟨n-8,by omega⟩
  rw [show k+8-1 = k+7 by omega, show k+8-2 = k+6 by omega, show k+8-3 = k+5 by omega, show k+8-4 = k+4 by omega, show k+8-5 = k+3 by omega]
  rw [closed (k+8) (by omega), closed (k+7) (by omega), closed (k+6) (by omega), closed (k+5) (by omega), closed (k+4) (by omega), closed (k+3) (by omega)]
  push_cast
  ring

private theorem generating : (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^5 = X^2 * (37 + 120*X + 254*X^2 + 204*X^3 - 171*X^4 + 68*X^5)) := by
  open PowerSeries in
  let A : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  let X : PowerSeries ℚ := PowerSeries.X
  have den : A*(1-X)^5 = A - (5 • A)*X^1 + (10 • A)*X^2 - (10 • A)*X^3 + (5 • A)*X^4 - A*X^5 := by
    simp only [nsmul_eq_mul]
    ring
  have num : X^2*(37 + 120*X + 254*X^2 + 204*X^3 - 171*X^4 + 68*X^5) = PowerSeries.C (37 : ℚ)*X^2 + PowerSeries.C (120 : ℚ)*X^3 + PowerSeries.C (254 : ℚ)*X^4 + PowerSeries.C (204 : ℚ)*X^5 - PowerSeries.C (171 : ℚ)*X^6 + PowerSeries.C (68 : ℚ)*X^7 := by
    norm_num [map_ofNat]
    ring
  change A*(1-X)^5 = _
  rw [den,num]
  ext n
  simp only [map_add, map_sub, X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C,
    map_nsmul, A, PowerSeries.coeff_mk]
  by_cases big : 8 ≤ n
  · simp (disch := omega) only [if_neg, if_pos, nsmul_eq_mul]
    norm_num
    linarith [recurrence n big]
  · interval_cases n <;> norm_num [first0,first1,first2,first3,first4,first5,first6,first7]

end OMA.A165373Proof

open OMA.S_oeis_a165373 OMA.A165373Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a165373.main := by
  exact ⟨generating,closed,recurrence⟩
