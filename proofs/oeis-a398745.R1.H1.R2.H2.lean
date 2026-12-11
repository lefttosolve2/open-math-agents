import OMAReductions.R_oeis_a398745_R1_H1_R2

/-!
Igor Zhuk posed OEIS A398745. KoaOkano supplied the periodic-point criterion.
David N. Breslauer found early avoiding cycles. The parent reduction by
i-qedaudit identifies these seven Pell terms and the two finite inverse basins.

Five explicit cycles avoid the three targets. For each of the two remaining
fields, the rows list a set containing the targets and omitting 2. In the fibre
over y the cubic relation is X³ = aX − ay, where 2a = 1. The Bézout multiplier
in each row takes Xᵖ − X to the product of the listed linear factors modulo that
cubic. Fermat's identity then forces every predecessor into the list.
-/

namespace PellOrbitCertificate

private structure Quad (K : Type*) where
  c : K
  l : K
  q : K
deriving DecidableEq

private def val {K : Type*} [CommRing K] (v : Quad K) (x : K) : K := v.c + v.l*x + v.q*x^2

-- Multiply two reduced polynomials using X³ = aX + b.
private def mulQ {K : Type*} [CommRing K] (a b : K) (u v : Quad K) : Quad K :=
  let h := u.l*v.q + u.q*v.l
  let t := u.q*v.q
  ⟨u.c*v.c + h*b, u.c*v.l + u.l*v.c + h*a + t*b, u.c*v.q + u.l*v.l + u.q*v.c + t*a⟩

private theorem val_mul {K : Type*} [CommRing K] {a b x : K} (hx : x^3 = a*x + b)
    (u v : Quad K) : val (mulQ a b u v) x = val u x * val v x := by
  dsimp [val, mulQ]
  linear_combination -(u.l*v.q + u.q*v.l + u.q*v.q*x) * hx

private def degreeBits : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * degreeBits bs
  | true :: bs => 2 * degreeBits bs + 1

private def powQ {K : Type*} [CommRing K] (a b : K) : List Bool → Quad K
  | [] => ⟨1, 0, 0⟩
  | bit :: bs =>
    let r := powQ a b bs
    let s := mulQ a b r r
    if bit then mulQ a b s ⟨0,1,0⟩ else s

private theorem val_pow {K : Type*} [CommRing K] {a b x : K} (hx : x^3 = a*x + b)
    (bs : List Bool) : val (powQ a b bs) x = x ^ degreeBits bs := by
  induction bs with
  | nil => simp [powQ, val, degreeBits]
  | cons bit bs ih =>
    have var : val (⟨0,1,0⟩ : Quad K) x = x := by simp [val]
    cases bit <;> simp [powQ, degreeBits, val_mul hx, ih, two_mul, pow_add, var]

private def minusX {K : Type*} [CommRing K] (v : Quad K) : Quad K := ⟨v.c,v.l-1,v.q⟩

private theorem val_minusX {K : Type*} [CommRing K] (v : Quad K) (x : K) :
    val (minusX v) x = val v x - x := by dsimp [val, minusX]; ring

private def factors {K : Type*} [CommRing K] (a b : K) : List K → Quad K
  | [] => ⟨1,0,0⟩
  | r :: rs => mulQ a b ⟨-r,1,0⟩ (factors a b rs)

private theorem mem_of_val_zero {K : Type*} [Field K] {a b x : K} (hx : x^3 = a*x+b)
    (rs : List K) (h : val (factors a b rs) x = 0) : x ∈ rs := by
  induction rs with
  | nil => simp [factors, val] at h
  | cons r rs ih =>
    rw [factors, val_mul hx, mul_eq_zero] at h
    rcases h with h | h
    · simp [val] at h
      exact List.mem_cons.mpr (Or.inl (by linear_combination h))
    · exact List.mem_cons.mpr (Or.inr (ih h))

private structure Fibre (K : Type*) where
  image : K
  roots : List K
  bezout : Quad K

private def valid {p : ℕ} (a : ZMod p) (bs : List Bool) (s : List (ZMod p))
    (row : Fibre (ZMod p)) : Bool :=
  let b := -(a*row.image)
  decide (mulQ a b row.bezout (minusX (powQ a b bs)) = factors a b row.roots) &&
    row.roots.all fun w => decide (w ∈ s)

private theorem back {p : ℕ} [Fact p.Prime] {a x : ZMod p} (ha : 2*a=1)
    (bs : List Bool) (he : degreeBits bs = p) (s : List (ZMod p)) (row : Fibre (ZMod p))
    (h : valid a bs s row = true) (hy : x*(1-2*x^2)=row.image) : x ∈ s := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hx : x^3 = a*x + -(a*row.image) := by
    rw [← hy]
    linear_combination -(x^3)*ha
  apply h.2 x
  apply mem_of_val_zero hx row.roots
  rw [← h.1, val_mul hx, val_minusX, val_pow hx, he, ZMod.pow_card, sub_self, mul_zero]

private theorem misses {p : ℕ} (hp : p.Prime) (a : ZMod p) (ha : 2*a=1)
    (bs : List Bool) (he : degreeBits bs = p) (rows : List (Fibre (ZMod p)))
    (hcheck : rows.all (valid a bs (rows.map Fibre.image)) = true)
    (htraps : (-1 : ZMod p) ∈ rows.map Fibre.image ∧ (0 : ZMod p) ∈ rows.map Fibre.image ∧
      (1 : ZMod p) ∈ rows.map Fibre.image) (houtside : (2 : ZMod p) ∉ rows.map Fibre.image) :
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := fun z : ZMod p => z*(1-2*z^2)
  let s := rows.map Fibre.image
  have pull (x : ZMod p) (hx : f x ∈ s) : x ∈ s := by
    obtain ⟨r,hr,er⟩ := List.mem_map.mp hx
    exact back ha bs he s r (List.all_eq_true.mp hcheck r hr) er.symm
  have pull_many (j : ℕ) (x : ZMod p) (hx : f^[j] x ∈ s) : x ∈ s := by
    induction j generalizing x with
    | zero => exact hx
    | succ j ih => exact pull x (ih (f x) (by simpa [Function.iterate_succ_apply] using hx))
  intro h
  obtain ⟨j,hj⟩ := h 2
  apply houtside (pull_many j 2 ?_)
  change f^[j] 2 = -1 ∨ f^[j] 2 = 0 ∨ f^[j] 2 = 1 at hj
  rcases hj with h | h | h
  · exact h ▸ htraps.1
  · exact h ▸ htraps.2.1
  · exact h ▸ htraps.2.2

private def pell : ℕ → ℕ × ℕ :=
  Nat.rec (0,1) (fun _ (t : ℕ × ℕ) => (3*t.1+2*t.2+1, 4*t.1+3*t.2+2))

private def avoids (p : ℕ) : Prop :=
  ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
    y = -1 ∨ y = 0 ∨ y = 1)

set_option maxRecDepth 4096 in
private theorem value14 : (pell 14).2 = 44560482149 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem value26 : (pell 26).2 = 68480406462161287469 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem value29 : (pell 29).2 = 13558774610046711780701 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem value50 : (pell 50).2 = 161733217200188571081311986634082331709 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem value90 : (pell 90).2 = 677413820257085084326543915514677342490435733542987756429585398537901 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem value261 : (pell 261).2 = 54971607658948646301386783144964782698772613513307493180078896702918825851648683235325858118170150873214978343601463118106546653220435805362395962991295556488036606954237309847762149971207793263738989 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem value650 : (pell 650).2 = 346434895614929444828445967916634653215454504812454865104089892164276080684080254746939261017687341632569935171059945916359539268094914543114024020158787741692287531903178502306292484033576487391159597130834863729261484555671037916432206867189514675750227327687799973497042239286045783392065227614939379139866240959756584073664244580698830046194724340448293320938108876004367449471918175071251610962540447986139876845105399212429593945098472125140242905536711601925585608153109062121115635939797709 := by decide +kernel

private theorem trap14 : avoids 44560482149 :=
  CollapsePrime.noncollapse_cycle (d := 10) (x := (11330146807 : ZMod 44560482149))
    (by decide) (by decide +kernel) (by decide +kernel)

private def rows26 : List (Fibre (ZMod 68480406462161287469)) := [
  ⟨0, [0], ⟨34240203231080643734, 0, 0⟩⟩,
  ⟨1, [20057446674355970889, 48422959787805316581, 68480406462161287468], ⟨0, 0, 0⟩⟩,
  ⟨3920064937821757891, [], ⟨59767781766208836333, 68138688356737246442, 51960427650742840773⟩⟩,
  ⟨5462646257673418462, [], ⟨46439839013949417051, 22771552368894950559, 16467593962065296562⟩⟩,
  ⟨5934233522838688601, [], ⟨26189822167741741174, 42488222126456577387, 28806728568578726170⟩⟩,
  ⟨9854298460660446492, [63017760204487869007], ⟨41669705649991404687, 31551494872658575361, 0⟩⟩,
  ⟨11755494350952260651, [], ⟨21544208800158554545, 41358264462933892727, 34106628749350750529⟩⟩,
  ⟨20057446674355970888, [9854298460660446492, 62546172939322598868, 64560341524339529578], ⟨0, 0, 0⟩⟩,
  ⟨20057446674355970889, [36388596331728002891], ⟨45092895312966185259, 65866547332396973943, 0⟩⟩,
  ⟨32091810130433284578, [56724912111209026818], ⟨7268637833228880308, 12966533400216216785, 0⟩⟩,
  ⟨36388596331728002891, [11755494350952260651], ⟨7268637833228880308, 55513873061945070684, 0⟩⟩,
  ⟨48422959787805316580, [32091810130433284578], ⟨45092895312966185259, 2613859129764313526, 0⟩⟩,
  ⟨48422959787805316581, [3920064937821757891, 5934233522838688601, 58626108001500840977], ⟨0, 0, 0⟩⟩,
  ⟨56724912111209026818, [], ⟨46936197662002732924, 41358264462933892727, 34373777712810536940⟩⟩,
  ⟨58626108001500840977, [5462646257673418462], ⟨41669705649991404687, 36928911589502712108, 0⟩⟩,
  ⟨62546172939322598868, [], ⟨42290584294419546295, 42488222126456577387, 39673677893582561299⟩⟩,
  ⟨63017760204487869007, [], ⟨22040567448211870418, 22771552368894950559, 52012812500095990907⟩⟩,
  ⟨64560341524339529578, [], ⟨8712624695952451136, 68138688356737246442, 16519978811418446696⟩⟩,
  ⟨68480406462161287468, [1, 20057446674355970888, 48422959787805316580], ⟨0, 0, 0⟩⟩]

private def bits26 : List Bool := [true, false, true, true, false, true, false, false, true, false, false, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, false, false, false, false, true, false, false, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, false, true, true, false, true, true, true]

private theorem trap26 (hp : Nat.Prime 68480406462161287469) : avoids 68480406462161287469 := by
  exact misses hp 34240203231080643735 (by decide +kernel) bits26 (by decide +kernel) rows26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem trap29 : avoids 13558774610046711780701 :=
  CollapsePrime.noncollapse_cycle (d := 4) (x := (1551936494949279951739 : ZMod 13558774610046711780701))
    (by decide) (by decide +kernel) (by decide +kernel)

private def rows50 : List (Fibre (ZMod 161733217200188571081311986634082331709)) := [
  ⟨0, [0], ⟨80866608600094285540655993317041165854, 0, 0⟩⟩,
  ⟨1, [47370562574818466708936539960450008969, 114362654625370104372375446673632322741, 161733217200188571081311986634082331708], ⟨0, 0, 0⟩⟩,
  ⟨47370562574818466708936539960450008968, [], ⟨32821735077099661616794718869290902545, 102010763388338117274077092530156613821, 51139330664901322883060735919844306823⟩⟩,
  ⟨47370562574818466708936539960450008969, [], ⟨33637996141290939278826926014170208186, 9140118768033088623415172109642250387, 148365964572353355363670124448909693906⟩⟩,
  ⟨114362654625370104372375446673632322740, [], ⟨128095221058897631802485060619912123523, 9140118768033088623415172109642250387, 13367252627835215717641862185172637803⟩⟩,
  ⟨114362654625370104372375446673632322741, [], ⟨128911482123088909464517267764791429164, 102010763388338117274077092530156613821, 110593886535287248198251250714238024886⟩⟩,
  ⟨161733217200188571081311986634082331708, [1, 47370562574818466708936539960450008968, 114362654625370104372375446673632322740], ⟨0, 0, 0⟩⟩]

private def bits50 : List Bool := [true, false, true, true, true, true, false, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, false, true, false, false, true, false, true, false, false, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, true, true, true, true, false, true, false, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, true]

private theorem trap50 (hp : Nat.Prime 161733217200188571081311986634082331709) : avoids 161733217200188571081311986634082331709 := by
  exact misses hp 80866608600094285540655993317041165855 (by decide +kernel) bits50 (by decide +kernel) rows50
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem trap90 : avoids 677413820257085084326543915514677342490435733542987756429585398537901 :=
  CollapsePrime.noncollapse_cycle (d := 4) (x := (26891117451292312036881462112825541972374213323297291015198233410428 : ZMod 677413820257085084326543915514677342490435733542987756429585398537901))
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem trap261 : avoids 54971607658948646301386783144964782698772613513307493180078896702918825851648683235325858118170150873214978343601463118106546653220435805362395962991295556488036606954237309847762149971207793263738989 :=
  CollapsePrime.noncollapse_cycle (d := 14) (x := (20649580017403845286738665350426334140551402326965876181693478158031611107905207069371473618474389622653239773965492695931337092438168029191528882696455629335730404286686621178594305028715048031374343 : ZMod 54971607658948646301386783144964782698772613513307493180078896702918825851648683235325858118170150873214978343601463118106546653220435805362395962991295556488036606954237309847762149971207793263738989))
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem trap650 : avoids 346434895614929444828445967916634653215454504812454865104089892164276080684080254746939261017687341632569935171059945916359539268094914543114024020158787741692287531903178502306292484033576487391159597130834863729261484555671037916432206867189514675750227327687799973497042239286045783392065227614939379139866240959756584073664244580698830046194724340448293320938108876004367449471918175071251610962540447986139876845105399212429593945098472125140242905536711601925585608153109062121115635939797709 :=
  CollapsePrime.noncollapse_cycle (d := 10) (x := (30703870851770270922508184994783819700528651742036683798942665473347365486220842263639889276955876685509380395577686788047870382598144180623384731942833981428992650415561564769203162638690831579688597434654570407203331400489614025981426176115408558975983089398646496838924142445980286314249788865128127411645021289583064063760251353238337665288563732949548504731216091493156616853517974165062766275513868283394743866194296983817423959852290489621912466344901919450309297219722405409427799849510409 : ZMod 346434895614929444828445967916634653215454504812454865104089892164276080684080254746939261017687341632569935171059945916359539268094914543114024020158787741692287531903178502306292484033576487391159597130834863729261484555671037916432206867189514675750227327687799973497042239286045783392065227614939379139866240959756584073664244580698830046194724340448293320938108876004367449471918175071251610962540447986139876845105399212429593945098472125140242905536711601925585608153109062121115635939797709))
    (by decide) (by decide +kernel) (by decide +kernel)

end PellOrbitCertificate

open PellOrbitCertificate in
theorem OMA.solution : OMA.R_oeis_a398745_R1_H1_R2.H2 := by
  change ∀ k ∈ ([14,26,29,50,90,261,650] : List ℕ), (pell k).2.Prime → avoids (pell k).2
  intro k hk hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [value14] at hp ⊢
    exact trap14
  · rw [value26] at hp ⊢
    exact trap26 hp
  · rw [value29] at hp ⊢
    exact trap29
  · rw [value50] at hp ⊢
    exact trap50 hp
  · rw [value90] at hp ⊢
    exact trap90
  · rw [value261] at hp ⊢
    exact trap261
  · rw [value650] at hp ⊢
    exact trap650
