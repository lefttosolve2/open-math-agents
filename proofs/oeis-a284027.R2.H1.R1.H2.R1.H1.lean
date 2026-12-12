import OMAReductions.R_oeis_a284027_R2_H1_R1_H2_R1

-- Step oeis-a284027.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284027.R2.H1.R1.H2.R1
-- Credit: @dysfunctionalsapien
-- H1 := ∀ t : ℕ, 26 ≤ t → t ≤ 31 → cell 782 t 2 1 = true

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

namespace Rule782Cert

-- By reflection only the first quadrant is needed. Each step shrinks the
-- certified square by one, so no boundary value is assumed.
def Valid (t : ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ x y : ℕ, x + t ≤ 34 → y + t ≤ 34 → cell 782 t x y = f x y

def prev (x : ℕ) := if x = 0 then 1 else x - 1

def update (f : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  Nat.testBit 782 ((f x y).toNat + 2 * ((f (x+1) y).toNat +
    (f (prev x) y).toNat + (f x (y+1)).toNat + (f x (prev y)).toNat))

theorem extend {t : ℕ} {f g : ℕ → ℕ → Bool} (h : Valid t f)
    (test : ∀ x < 34 - t, ∀ y < 34 - t, update f x y = g x y) :
    Valid (t+1) g := by
  intro x y hx hy
  have subY (u v : ℕ) : cell 782 t u ((v : ℤ) - 1) = cell 782 t u (prev v) := by
    cases v with
    | zero => simpa [prev] using cell_neg_j t u 1
    | succ v => simp [prev]
  have subX : cell 782 t ((x : ℤ) - 1) y = cell 782 t (prev x) y := by
    rw [cell_swap, subY, cell_swap]
  have px : prev x + t ≤ 34 := by unfold prev; split <;> omega
  have py : prev y + t ≤ 34 := by unfold prev; split <;> omega
  simp only [cell]
  rw [subX, subY, ← Nat.cast_add_one, ← Nat.cast_add_one,
    h x y (by omega) (by omega), h (x+1) y (by omega) (by omega),
    h (prev x) y px (by omega), h x (y+1) (by omega) (by omega),
    h x (prev y) (by omega) py]
  exact test x (by omega) y (by omega)

def frame (bits x y : ℕ) : Bool := bits.testBit (35*x+y)

theorem step0 : Valid 0 (fun x y => decide (x = 0 ∧ y = 0)) := by
  intro x y _ _
  simp [cell]

set_option maxHeartbeats 4000000 in
theorem step1 : Valid 1 (frame 34359738371) :=
  extend step0 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step2 : Valid 2 (frame 1180591620751771041799) :=
  extend step1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step3 : Valid 3 (frame 40564819210845115710184175435789) :=
  extend step2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step4 : Valid 4 (frame 1393796574948728765555646916129989358256153) :=
  extend step3 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step5 : Valid 5 (frame 47890485656240416548463401256694773688297216230293563) :=
  extend step4 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step6 : Valid 6 (frame 1645504557369096527816784785405446562024834638947591434667032703) :=
  extend step5 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step7 : Valid 7 (frame 56539106077844812218820700092864655516920947021048514036380348300004425943) :=
  extend step6 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step8 : Valid 8 (frame 1942668892282268176995661214485018400693110950200203890760284858124025439224091115927) :=
  extend step7 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step9 : Valid 9 (frame 66749594878356446751578154636633088609466620428108975748176356754358416924054083782788576707517) :=
  extend step8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step10 : Valid 10 (frame 2293498616056821106496948017622568011716877570909599140998309596066693773045672957666716223693577124841453) :=
  extend step9 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step11 : Valid 11 (frame 78804012399669454272795293114635058751964277710938031892223332855935792779016921334688735184895486196935834430606693) :=
  extend step10 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step12 : Valid 12 (frame 2707685248243662273704421057359035400740193131305064773708913964244398497637584114833209610660341278040550297278987066056644901) :=
  extend step11 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step13 : Valid 13 (frame 93035356717960737734886826205983091658030724670104095044402811008445202849354054916952581268504038338048866722145276527909543692642302861) :=
  extend step12 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step14 : Valid 14 (frame 3196670515616611401663547042035748556337814759630242068581316665140055211686150096032949893069705006326115717893328279340660532243437785340083994521) :=
  extend step13 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step15 : Valid 15 (frame 109836762571679766986653282346981108802424544720836216461079007159311735292176776113800714249455827435440983202891060758503847255830735635053499040367382681371) :=
  extend step14 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step16 : Valid 16 (frame 3773962424931378114810037677459398597218956742914564899407034615221813820312419648277360373070889137396558608642687187908406849396888396385260614695742511486501709256223) :=
  extend step15 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step17 : Valid 17 (frame 129672361538852917228087206559641932808574974171985662146293727386027720040231974784586917915083894850683939960076612224333112705503164231530020934758133540067783188515220443348503) :=
  extend step16 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step18 : Valid 18 (frame 26417736973860626228262561833904628554122125950973256953706370997408913075071754759211987533466672992725733231605851213419481232534218663387381426262032368509402120055575) :=
  extend step17 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step19 : Valid 19 (frame 439347050257949033305877556059589697857603415608365366145545791424033758539527385134264280038021154523496253394223301995869518529326564580369068273826405572885) :=
  extend step18 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step20 : Valid 20 (frame 6393341031698399586876282494025113254046206217140945478347384526131988568239833474128717328006536553760949260094251725786326943638358584917667881233) :=
  extend step19 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step21 : Valid 21 (frame 186070713430506104973916759963740935843831936441611068402172790182474882328197240313783830453346261656470856508979871567872417442769666323) :=
  extend step20 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step22 : Valid 22 (frame 10830740993447473169353310872036055629658000475987548678394203532117574446178937799761853412721802177714664877820349904033153027) :=
  extend step21 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step23 : Valid 23 (frame 6146712967123760463707828401499561354195239907303738881195713047783381204979962946661349426842707976094782382583840769) :=
  extend step22 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step24 : Valid 24 (frame 917399446398965586821085780194933274636581521473784459412343914546935243002424505780060918208456527049654273) :=
  extend step23 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step25 : Valid 25 (frame 20024878463145597611519913096647042357319552765220149990589857811799107200855361728741463140859907) :=
  extend step24 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step26 : Valid 26 (frame 897513028226153188284370148788019620541266141583429223882676436088914347617913336233987) :=
  extend step25 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step27 : Valid 27 (frame 2261564243038099279114807373147793267328556422667565259217876193345403879425) :=
  extend step26 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step28 : Valid 28 (frame 148095410159100105736658603484002788144406243659368467602021023745) :=
  extend step27 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step29 : Valid 29 (frame 957809713099719992620758814822831493796085325897924611) :=
  extend step28 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step30 : Valid 30 (frame 36238710948261299712314756829862124584960003) :=
  extend step29 (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem step31 : Valid 31 (frame 2361183241640981037057) :=
  extend step30 (by decide +kernel)

end Rule782Cert

open Rule782Cert

theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1_H2_R1.H1 := by
  intro t hlo hhi
  interval_cases t
  · exact (step26 2 1 (by decide) (by decide)).trans (by decide)
  · exact (step27 2 1 (by decide) (by decide)).trans (by decide)
  · exact (step28 2 1 (by decide) (by decide)).trans (by decide)
  · exact (step29 2 1 (by decide) (by decide)).trans (by decide)
  · exact (step30 2 1 (by decide) (by decide)).trans (by decide)
  · exact (step31 2 1 (by decide) (by decide)).trans (by decide)


