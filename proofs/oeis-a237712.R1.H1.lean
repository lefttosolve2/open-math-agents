import OMAReductions.R_oeis_a237712_R1

-- Target from reductions/oeis-a237712.R1.lean (Apache-2.0).
namespace PrimeCountCertificate

-- Above 400, every composite number in the range has a factor in 400 factorial.
private def smallPrime (n : ℕ) : Bool :=
  if n ≤ 400 then decide n.Prime else n.gcd 64034522846623895262347970319503005850702583026002959458684445942802397169186831436278478647463264676294350575035856810848298162883517435228961988646802997937341654150838162426461942352307046244325015114448670890662773914918117331955996440709549671345290477020322434911210797593280795101545372667251627877890009349763765710326350331533965349868386831339352024373788157786791506311858702618270169819740062983025308591298346162272304558339520759611505302236086810433297255194852674432232438669948422404232599805551610635942376961399231917134063858996537970147827206606320217379472010321356624613809077942304597360699567595836096158715129913822286578579549361617654480453222007825818400848436415591229454275384803558374518022675900061399560145595206127211192918105032491008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 == 1

private theorem smallPrime_spec {n : ℕ} (hn : n ≤ 160000) :
    smallPrime n = true ↔ n.Prime := by
  unfold smallPrime
  split
  · simp
  · rename_i h
    have fac : Nat.factorial 400 = 64034522846623895262347970319503005850702583026002959458684445942802397169186831436278478647463264676294350575035856810848298162883517435228961988646802997937341654150838162426461942352307046244325015114448670890662773914918117331955996440709549671345290477020322434911210797593280795101545372667251627877890009349763765710326350331533965349868386831339352024373788157786791506311858702618270169819740062983025308591298346162272304558339520759611505302236086810433297255194852674432232438669948422404232599805551610635942376961399231917134063858996537970147827206606320217379472010321356624613809077942304597360699567595836096158715129913822286578579549361617654480453222007825818400848436415591229454275384803558374518022675900061399560145595206127211192918105032491008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
    rw [← fac, beq_iff_eq]
    change n.Coprime (Nat.factorial 400) ↔ n.Prime
    constructor
    · intro hc
      have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith [Nat.zero_le (n.minFac - 401), show 401 ≤ n.minFac by omega,
        Nat.mul_self_le_mul_self (show 401 ≤ n.minFac by omega)]
    · exact fun hp ↦ hp.coprime_factorial_of_lt (by omega)

-- Count the primes in (a, a + len].
private def tally (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tally a i + (if smallPrime (a + (i + 1)) then 1 else 0)

private theorem tally_spec (a len : ℕ) (h : a + len ≤ 160000) :
    Nat.primeCounting (a + len) = Nat.primeCounting a + tally a len := by
  induction len with
  | zero => simp [tally]
  | succ i ih =>
    have step (x : ℕ) : Nat.primeCounting (x + 1) =
        Nat.primeCounting x + (if (x+1).Prime then 1 else 0) :=
      Nat.count_succ Nat.Prime (x + 1)
    rw [← Nat.add_assoc, step, ih (by omega), tally]
    simp only [Nat.add_assoc, smallPrime_spec h]

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => every f i && f i

private theorem every_spec {f : ℕ → Bool} {len : ℕ} (h : every f len = true)
    {i : ℕ} (hi : i < len) : f i = true := by
  induction len with
  | zero => omega
  | succ m ih =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i = m
    · simpa [he] using right
    · exact ih left (by omega)

-- Sixteen bits per checkpoint, with the earliest entries in the low bits.
private def checkpoint (j : ℕ) : ℕ := (0x33a5339c33933388337c337133653357334d33453337332b33243318330b32fe32f332e832db32d332c832be32b232a9329c328d3287327e3274326b326132543247323d32323227321c3213320a31ff31f231e931dc31d231c731bc31b331a431943188317e3176316c316131513145313a312d31243119310f310530fe30f530e830db30d030c830be30b230aa309f30923089307e307330673058304d30433036302d3026301a300e30032ff92fef2fe22fdb2fcf2fc82fc02fb32fa62f9a2f8e2f832f7a2f712f682f5d2f4e2f432f392f2f2f202f172f0b2f012ef22ee62edb2ed32eca2ebf2eaf2ea32e9a2e8d2e842e7c2e732e692e5e2e532e492e3d2e352e282e1f2e122e052dfc2df22de52dda2dd12dc92db82db12da42d982d8e2d852d792d6f2d632d582d492d402d372d2d2d222d162d0e2d012cf62ceb2cdf2cd12cc62cc12cb52ca82c9b2c8f2c872c7b2c6b2c5e2c522c4a2c402c352c2a2c1f2c122c062bf92bf12be82bdd2bd12bc92bbc2bb02ba62b9d2b942b882b7f2b742b662b592b4f2b462b3a2b2f2b242b172b0d2b042afa2aef2ae52ad92ad12ac32ab22aa72a9d2a952a882a7e2a742a6b2a5e2a502a482a402a342a2a2a1d2a142a092a0029f829ee29e129d129c229ba29b229a829a129942986297c297329632959294d2945293b292f29262917290d290328f428ed28e128dc28d328c328bb28b028a32897288e288128742867285c28542848283e28302826281b280f280427fc27f527eb27e227d627cc27bf27af27a7279c278c27812779276c27652759274e27422735272d2725271a270b26ff26f326ea26e026d426c426ba26b226a5269e2692268a267f2677266d26652658264d264426362628261c2611260525f925ec25e025d525c825bf25b425aa259e25922589257e2575256c255e25542548253d25342526251b250d250124f724ec24df24d524cf24c324b724af24a22498248d2483247c246f24632457244f24432437242c24242417240c240023f623e823dc23d023c323ba23ac23a32397238a237f23752369235c2353234d233f23352328231b2312230522f722e922e022d022c322b922ad22a3229b22912285227a226c22622257224e22432238222c22242217220821fc21f021e521d721cb21c121b621a8219d218f2184217c2173216b21642159214f214221332126211c2110210520f920f220e720dd20d320c420b720ab20a32099208e20812077206e20612055204b20412035202b201e201320061ffb1ff11fe81fdd1fd41fc61fb81fb11fa71f9f1f911f861f791f701f621f591f491f3f1f321f261f1d1f101f061efa1eeb1ee01ed21ec71ebe1eb31ea41e9d1e901e821e771e6c1e611e551e481e3f1e351e2a1e201e121e0b1e011df51dea1de11dd31dc61db71dab1d9e1d951d8a1d7e1d741d6b1d5d1d541d4a1d3f1d321d291d1c1d0d1d051cf81ceb1ce11cd81ccb1cc11cb31ca81c9d1c8f1c841c791c711c631c571c4b1c421c3b1c2f1c201c161c091bfe1bf61be91bdd1bd01bc21bb71baf1ba21b921b871b7c1b6c1b611b571b4b1b401b351b271b1a1b0f1b021afa1af61ae51add1ad01ac51aba1aaf1aa41a981a8f1a871a7c1a731a651a571a4e1a401a321a271a1a1a0e1a0219f619ec19e019d519ce19c319b619ac199f198e19841979196e195f1955194a19411935192c19221918190d190618f918e918db18cc18c018b818ac18a01896188b187e1877186d18601852184918401832182318181810180717fd17f117e417d817ce17c317b917ac17a2179a178c178217731769175b174b173d1737172c17221714170c16fd16f016e616d816cb16c116b616aa169c1691168316751669165a164f16441638162f161e1612160515fb15f015e515d915ce15c515ba15ac159c15901588157f15711565155a154d15421538152c151f1512150814fb14ee14e514db14cf14c314b814ab149f149114811477146d14601454144c14421437142a14201411140413f913ec13e113d313c913bb13ae13a51396138a137e13711366135c13521346133b132c131d1313130612fa12f112e812db12cf12c212b712ac129f1294128a127f1273126a125c12521246123c123012231217120a120311f411e711d811cd11c311b711ab11a3119a118f118311771167115e114c1141113311271117110b10fd10f110e610da10cc10c010b310a7109c10901087107e107110651057104c104110361028101c100d10020ff70fe80fdb0fd40fc60fb90fb20fa60f9b0f910f810f760f690f5e0f520f440f360f2a0f1c0f110f040ef90eeb0ee00ed30ecc0ec00eb40ea70e9a0e900e840e790e6c0e5e0e520e440e3a0e2f0e230e170e060df90dea0de10dd40dc50db80daf0da10d940d830d770d680d5f0d560d490d3c0d340d250d160d0a0cfd0cf20ce50cd80ccf0cc30cb30caa0c9e0c950c880c7f0c710c640c570c4d0c400c340c200c140c080bfe0bf30be50bd70bc80bbd0bb10ba80b9f0b910b840b780b660b5d0b500b430b360b2a0b1d0b100b020afa0aeb0add0ad10ac50ab90aaf0aa50a9a0a8d0a840a740a670a570a4b0a3a0a300a250a190a0b09fd09f209e309d509cb09bd09b209a209970989097d096d095d095409450938092a091e0913090808fa08ee08df08d108c308b708ae089d088e08800875086a08620855084d083e083108220814080507fa07ed07e007d207c207b707aa079c079207840778076c0761075507460738072c071c0710070206f106e406d906cb06ba06ad06a006910687067b06700661065306450638062c06210613060405f605ea05da05ca05bd05af05a0059205810577056d055e055205450538052a051e050f050304f704e604da04cd04bf04af04a004950485047604670459044c043c042c04210414040403f503ea03db03cd03be03ad03a103940389037903690359034b0342033003210311030702f502e302d702c402b902ad029b028b027f026f025f02520242023402250214020601f601e201d401c401b701a8019901860177016801560146013501250116010500f200de00cf00be00ac009a008700730061004c0036001f0000 >>> (16 * j)) % 65536

private def validBlock (j : ℕ) : Bool :=
  checkpoint j + tally (128 * j) 128 == checkpoint (j + 1)

private theorem blocks_0 : every (fun i ↦ validBlock (0 + i)) 32 = true := by
  decide +kernel

private theorem blocks_32 : every (fun i ↦ validBlock (32 + i)) 32 = true := by
  decide +kernel

private theorem blocks_64 : every (fun i ↦ validBlock (64 + i)) 32 = true := by
  decide +kernel

private theorem blocks_96 : every (fun i ↦ validBlock (96 + i)) 32 = true := by
  decide +kernel

private theorem blocks_128 : every (fun i ↦ validBlock (128 + i)) 32 = true := by
  decide +kernel

private theorem blocks_160 : every (fun i ↦ validBlock (160 + i)) 32 = true := by
  decide +kernel

private theorem blocks_192 : every (fun i ↦ validBlock (192 + i)) 32 = true := by
  decide +kernel

private theorem blocks_224 : every (fun i ↦ validBlock (224 + i)) 32 = true := by
  decide +kernel

private theorem blocks_256 : every (fun i ↦ validBlock (256 + i)) 32 = true := by
  decide +kernel

private theorem blocks_288 : every (fun i ↦ validBlock (288 + i)) 32 = true := by
  decide +kernel

private theorem blocks_320 : every (fun i ↦ validBlock (320 + i)) 32 = true := by
  decide +kernel

private theorem blocks_352 : every (fun i ↦ validBlock (352 + i)) 32 = true := by
  decide +kernel

private theorem blocks_384 : every (fun i ↦ validBlock (384 + i)) 32 = true := by
  decide +kernel

private theorem blocks_416 : every (fun i ↦ validBlock (416 + i)) 32 = true := by
  decide +kernel

private theorem blocks_448 : every (fun i ↦ validBlock (448 + i)) 32 = true := by
  decide +kernel

private theorem blocks_480 : every (fun i ↦ validBlock (480 + i)) 32 = true := by
  decide +kernel

private theorem blocks_512 : every (fun i ↦ validBlock (512 + i)) 32 = true := by
  decide +kernel

private theorem blocks_544 : every (fun i ↦ validBlock (544 + i)) 32 = true := by
  decide +kernel

private theorem blocks_576 : every (fun i ↦ validBlock (576 + i)) 32 = true := by
  decide +kernel

private theorem blocks_608 : every (fun i ↦ validBlock (608 + i)) 32 = true := by
  decide +kernel

private theorem blocks_640 : every (fun i ↦ validBlock (640 + i)) 32 = true := by
  decide +kernel

private theorem blocks_672 : every (fun i ↦ validBlock (672 + i)) 32 = true := by
  decide +kernel

private theorem blocks_704 : every (fun i ↦ validBlock (704 + i)) 32 = true := by
  decide +kernel

private theorem blocks_736 : every (fun i ↦ validBlock (736 + i)) 32 = true := by
  decide +kernel

private theorem blocks_768 : every (fun i ↦ validBlock (768 + i)) 32 = true := by
  decide +kernel

private theorem blocks_800 : every (fun i ↦ validBlock (800 + i)) 32 = true := by
  decide +kernel

private theorem blocks_832 : every (fun i ↦ validBlock (832 + i)) 32 = true := by
  decide +kernel

private theorem blocks_864 : every (fun i ↦ validBlock (864 + i)) 32 = true := by
  decide +kernel

private theorem blocks_896 : every (fun i ↦ validBlock (896 + i)) 32 = true := by
  decide +kernel

private theorem blocks_928 : every (fun i ↦ validBlock (928 + i)) 32 = true := by
  decide +kernel

private theorem blocks_960 : every (fun i ↦ validBlock (960 + i)) 32 = true := by
  decide +kernel

private theorem blocks_992 : every (fun i ↦ validBlock (992 + i)) 32 = true := by
  decide +kernel

private theorem blocks_1024 : every (fun i ↦ validBlock (1024 + i)) 32 = true := by
  decide +kernel

private theorem blocks_1056 : every (fun i ↦ validBlock (1056 + i)) 32 = true := by
  decide +kernel

private theorem blocks_1088 : every (fun i ↦ validBlock (1088 + i)) 25 = true := by
  decide +kernel

private theorem blocks_ok (j : ℕ) (hj : j < 1113) : validBlock j = true := by
  by_cases h1 : j < 544
  · by_cases h2 : j < 256
    · by_cases h3 : j < 128
      · by_cases h4 : j < 64
        · by_cases h5 : j < 32
          · have h := every_spec blocks_0 (i := j - 0) (by omega)
            simpa only [show 0 + (j - 0) = j by omega] using h
          · have h := every_spec blocks_32 (i := j - 32) (by omega)
            simpa only [show 32 + (j - 32) = j by omega] using h
        · by_cases h5 : j < 96
          · have h := every_spec blocks_64 (i := j - 64) (by omega)
            simpa only [show 64 + (j - 64) = j by omega] using h
          · have h := every_spec blocks_96 (i := j - 96) (by omega)
            simpa only [show 96 + (j - 96) = j by omega] using h
      · by_cases h4 : j < 192
        · by_cases h5 : j < 160
          · have h := every_spec blocks_128 (i := j - 128) (by omega)
            simpa only [show 128 + (j - 128) = j by omega] using h
          · have h := every_spec blocks_160 (i := j - 160) (by omega)
            simpa only [show 160 + (j - 160) = j by omega] using h
        · by_cases h5 : j < 224
          · have h := every_spec blocks_192 (i := j - 192) (by omega)
            simpa only [show 192 + (j - 192) = j by omega] using h
          · have h := every_spec blocks_224 (i := j - 224) (by omega)
            simpa only [show 224 + (j - 224) = j by omega] using h
    · by_cases h3 : j < 384
      · by_cases h4 : j < 320
        · by_cases h5 : j < 288
          · have h := every_spec blocks_256 (i := j - 256) (by omega)
            simpa only [show 256 + (j - 256) = j by omega] using h
          · have h := every_spec blocks_288 (i := j - 288) (by omega)
            simpa only [show 288 + (j - 288) = j by omega] using h
        · by_cases h5 : j < 352
          · have h := every_spec blocks_320 (i := j - 320) (by omega)
            simpa only [show 320 + (j - 320) = j by omega] using h
          · have h := every_spec blocks_352 (i := j - 352) (by omega)
            simpa only [show 352 + (j - 352) = j by omega] using h
      · by_cases h4 : j < 448
        · by_cases h5 : j < 416
          · have h := every_spec blocks_384 (i := j - 384) (by omega)
            simpa only [show 384 + (j - 384) = j by omega] using h
          · have h := every_spec blocks_416 (i := j - 416) (by omega)
            simpa only [show 416 + (j - 416) = j by omega] using h
        · by_cases h5 : j < 480
          · have h := every_spec blocks_448 (i := j - 448) (by omega)
            simpa only [show 448 + (j - 448) = j by omega] using h
          · by_cases h6 : j < 512
            · have h := every_spec blocks_480 (i := j - 480) (by omega)
              simpa only [show 480 + (j - 480) = j by omega] using h
            · have h := every_spec blocks_512 (i := j - 512) (by omega)
              simpa only [show 512 + (j - 512) = j by omega] using h
  · by_cases h2 : j < 832
    · by_cases h3 : j < 672
      · by_cases h4 : j < 608
        · by_cases h5 : j < 576
          · have h := every_spec blocks_544 (i := j - 544) (by omega)
            simpa only [show 544 + (j - 544) = j by omega] using h
          · have h := every_spec blocks_576 (i := j - 576) (by omega)
            simpa only [show 576 + (j - 576) = j by omega] using h
        · by_cases h5 : j < 640
          · have h := every_spec blocks_608 (i := j - 608) (by omega)
            simpa only [show 608 + (j - 608) = j by omega] using h
          · have h := every_spec blocks_640 (i := j - 640) (by omega)
            simpa only [show 640 + (j - 640) = j by omega] using h
      · by_cases h4 : j < 736
        · by_cases h5 : j < 704
          · have h := every_spec blocks_672 (i := j - 672) (by omega)
            simpa only [show 672 + (j - 672) = j by omega] using h
          · have h := every_spec blocks_704 (i := j - 704) (by omega)
            simpa only [show 704 + (j - 704) = j by omega] using h
        · by_cases h5 : j < 768
          · have h := every_spec blocks_736 (i := j - 736) (by omega)
            simpa only [show 736 + (j - 736) = j by omega] using h
          · by_cases h6 : j < 800
            · have h := every_spec blocks_768 (i := j - 768) (by omega)
              simpa only [show 768 + (j - 768) = j by omega] using h
            · have h := every_spec blocks_800 (i := j - 800) (by omega)
              simpa only [show 800 + (j - 800) = j by omega] using h
    · by_cases h3 : j < 960
      · by_cases h4 : j < 896
        · by_cases h5 : j < 864
          · have h := every_spec blocks_832 (i := j - 832) (by omega)
            simpa only [show 832 + (j - 832) = j by omega] using h
          · have h := every_spec blocks_864 (i := j - 864) (by omega)
            simpa only [show 864 + (j - 864) = j by omega] using h
        · by_cases h5 : j < 928
          · have h := every_spec blocks_896 (i := j - 896) (by omega)
            simpa only [show 896 + (j - 896) = j by omega] using h
          · have h := every_spec blocks_928 (i := j - 928) (by omega)
            simpa only [show 928 + (j - 928) = j by omega] using h
      · by_cases h4 : j < 1024
        · by_cases h5 : j < 992
          · have h := every_spec blocks_960 (i := j - 960) (by omega)
            simpa only [show 960 + (j - 960) = j by omega] using h
          · have h := every_spec blocks_992 (i := j - 992) (by omega)
            simpa only [show 992 + (j - 992) = j by omega] using h
        · by_cases h5 : j < 1056
          · have h := every_spec blocks_1024 (i := j - 1024) (by omega)
            simpa only [show 1024 + (j - 1024) = j by omega] using h
          · by_cases h6 : j < 1088
            · have h := every_spec blocks_1056 (i := j - 1056) (by omega)
              simpa only [show 1056 + (j - 1056) = j by omega] using h
            · have h := every_spec blocks_1088 (i := j - 1088) (by omega)
              simpa only [show 1088 + (j - 1088) = j by omega] using h

private theorem checkpoint_spec (j : ℕ) (hj : j ≤ 1113) :
    Nat.primeCounting (128 * j) = checkpoint j := by
  induction j with
  | zero =>
    rw [Nat.mul_zero, Nat.primeCounting_zero]
    decide +kernel
  | succ j ih =>
    have hb := beq_iff_eq.mp (blocks_ok j (by omega))
    rw [Nat.mul_succ, tally_spec _ _ (by omega), ih (by omega)]
    exact hb

private def countAt (n : ℕ) : ℕ :=
  checkpoint (n / 128) + tally (128 * (n / 128)) (n % 128)

private theorem countAt_spec (n : ℕ) (hn : n ≤ 142437) :
    countAt n = Nat.primeCounting n := by
  unfold countAt
  rw [← checkpoint_spec _ (by omega), ← tally_spec _ _ (by omega),
    Nat.div_add_mod]

-- A byte per witness, indexed by n - 6.
private def witness (i : ℕ) : ℕ := (0x4070c07010e20090e1805050d0129020204010607060619070104020113010513040e0807180308020502070b0a0109070207040103080c010e0107220503110b09030409020419010b0b04031e041701180d06020901020b01021406060502020a0509070f090c0b06040b080b190106070226080207101004030d0312010c0604060201103d0e060a0202010a01040903010f06021605010d070a0e05120704040c151e090a020301011505050a0308040c060b011e0620090a02190c010301100307014f010413050203040503050a010c060f080b100911090a2c03010202040e0d0e040c06031105010b0b030208080b0b010b011103170206051601040303140902090c0f160305010d1901050106031601031402010202080f050310010d1407080115021d0609241a08072605350f04041b0825011201062012050402032c041f32041604060110080d0411030b07090b070405060801090a04070a010707060914010e10030c04030b0d021a0105060c0503030a0e0110020301020107080d16030302010e15170d023709050407090306040503040c0b08021406130201080807050a0a010506030b1208021a1901070206140c030202011115080c0608141109010c0102040105020304020117060608040705020309080607190d010311210b06010d050405010a0c1b140601022303080c2301372c020b03020601010b0b0a021b0e03040d010a030a05040b0202010501130608011c1f0503070203090f0d0205030415060904020107010e12010a2303040104050b1419160b020207040a0721080e010c0c030705070302010214060e1001010505030c0901060a08011701070714070a081603010b03040407030b02110816010803020115070d13150801160407010708050208100e01091a120c020111050301040a0a0e02040f0a0606091716070106020408080b0c01040b0907074b0b0a010a051d02030504120301020d0b0801040e010901060901010b080a091703060405010402090e0e08330b0a070107050710040101020302010a020f041006030207020c03010d03020106070501030702160d040c06081401080f0205030702060701171f040f03051f04030e030e2517040505030727170104040c170a01020a0210010414090a1004100e03070a2a070a140b040410081c080319051c0702132a010a02240703010e01020204140303040a0501280603060109020b010b050d0701020108120304010e020105010b1210130d1f1404040a0704070301030908110805130d1c010e23060c0213110201020309330b0102010b020301090c1408070105040d030807030902070812010604030e020b0701060403010c091409010304030a0608090a01040b050b020501050d4104020e090301020111030706040407020e030207020203060d06050302030601020f040216010b0a040a0e070103072b0c010b0b17060102030102010c04020109020b1f02090507081813070602050110090527010915020206020226030501050105031209580204130109060a09010103020206040a0206010401050a0d020201020901040b060228100d0b01170e0a0d08010202170a0419010308021008010e030803011405010e12020b11060b230a0b060102040201090306020701390a030108060705032601100a110306130411010917040205180b010202010a06040f0b080506050b1a060d0b17080111030227010f070401090203041c0802060a1604011507010a01060d01060912040e17021308081629010408091002030d0e0103010302011801030202050d070611010701071105040907270208010f0405020703020a010511080d05110e0c081018010f0e010209030a090201100801020b020301060802041c10010e0e090102060204030103040301040c0a06030f0105021b0a070902010909031c131b01062702082102140108070309050507010317190601072601040e0202040b031302010c0116071502011b08110202192107010901060607090311070c010b020607020203021710010106071201190c06040b01050d28020114010d0807040213081c0601030b0803050304010b0a040c040101030807020e0113150206040304030503050b0107092003011504040305070a13170302050b02030c010b080a1a04040216040111211410030105020d05020606280201160301150208020604020b020c092305050c0802010430010401050b010a1717150206011d080506010403080502021a05010901102502101105130106010204050905030901120310090a0e0102031a1d031302070406010209040402010305010504030106060513010204141102030f010c040b0501060a0e011b0125080408050409011d020f04010e12050e060e020407040111020e01030502070113050e04100c06100a08160808021004021d090603011503010205030501010a041703030104081103060a1a040c040102040408030907051001090809022e130c010a01030a0401120504210509040a011203050b02061909090104010406020801090304280405090102010202100708010403030107040e0103020a0e0b030f050b0105010403060d02070a0201060207060d01080401060320050323180706030f010a080106010b1201020105030105030403200108060d15010d1605010a080c010d01030c01080c0306150c010d0202050405020501020c0701050d050103020f090b0501080302070203020101050701040102 >>> (8 * i)) % 256

private def validWitness (i : ℕ) : Bool :=
  let k := witness i
  let x := k * (i + 6)
  let p := x + countAt x
  decide (0 < k ∧ k < i + 6 ∧ x ≤ 142437 ∧ p ≤ 160000) && smallPrime p

private theorem witnesses_0 : every (fun i ↦ validWitness (0 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_64 : every (fun i ↦ validWitness (64 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_128 : every (fun i ↦ validWitness (128 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_192 : every (fun i ↦ validWitness (192 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_256 : every (fun i ↦ validWitness (256 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_320 : every (fun i ↦ validWitness (320 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_384 : every (fun i ↦ validWitness (384 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_448 : every (fun i ↦ validWitness (448 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_512 : every (fun i ↦ validWitness (512 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_576 : every (fun i ↦ validWitness (576 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_640 : every (fun i ↦ validWitness (640 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_704 : every (fun i ↦ validWitness (704 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_768 : every (fun i ↦ validWitness (768 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_832 : every (fun i ↦ validWitness (832 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_896 : every (fun i ↦ validWitness (896 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_960 : every (fun i ↦ validWitness (960 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1024 : every (fun i ↦ validWitness (1024 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1088 : every (fun i ↦ validWitness (1088 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1152 : every (fun i ↦ validWitness (1152 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1216 : every (fun i ↦ validWitness (1216 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1280 : every (fun i ↦ validWitness (1280 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1344 : every (fun i ↦ validWitness (1344 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1408 : every (fun i ↦ validWitness (1408 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1472 : every (fun i ↦ validWitness (1472 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1536 : every (fun i ↦ validWitness (1536 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1600 : every (fun i ↦ validWitness (1600 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1664 : every (fun i ↦ validWitness (1664 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1728 : every (fun i ↦ validWitness (1728 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1792 : every (fun i ↦ validWitness (1792 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1856 : every (fun i ↦ validWitness (1856 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1920 : every (fun i ↦ validWitness (1920 + i)) 64 = true := by
  decide +kernel

private theorem witnesses_1984 : every (fun i ↦ validWitness (1984 + i)) 11 = true := by
  decide +kernel

private theorem witnesses_ok (j : ℕ) (hj : j < 1995) : validWitness j = true := by
  by_cases h1 : j < 1024
  · by_cases h2 : j < 512
    · by_cases h3 : j < 256
      · by_cases h4 : j < 128
        · by_cases h5 : j < 64
          · have h := every_spec witnesses_0 (i := j - 0) (by omega)
            simpa only [show 0 + (j - 0) = j by omega] using h
          · have h := every_spec witnesses_64 (i := j - 64) (by omega)
            simpa only [show 64 + (j - 64) = j by omega] using h
        · by_cases h5 : j < 192
          · have h := every_spec witnesses_128 (i := j - 128) (by omega)
            simpa only [show 128 + (j - 128) = j by omega] using h
          · have h := every_spec witnesses_192 (i := j - 192) (by omega)
            simpa only [show 192 + (j - 192) = j by omega] using h
      · by_cases h4 : j < 384
        · by_cases h5 : j < 320
          · have h := every_spec witnesses_256 (i := j - 256) (by omega)
            simpa only [show 256 + (j - 256) = j by omega] using h
          · have h := every_spec witnesses_320 (i := j - 320) (by omega)
            simpa only [show 320 + (j - 320) = j by omega] using h
        · by_cases h5 : j < 448
          · have h := every_spec witnesses_384 (i := j - 384) (by omega)
            simpa only [show 384 + (j - 384) = j by omega] using h
          · have h := every_spec witnesses_448 (i := j - 448) (by omega)
            simpa only [show 448 + (j - 448) = j by omega] using h
    · by_cases h3 : j < 768
      · by_cases h4 : j < 640
        · by_cases h5 : j < 576
          · have h := every_spec witnesses_512 (i := j - 512) (by omega)
            simpa only [show 512 + (j - 512) = j by omega] using h
          · have h := every_spec witnesses_576 (i := j - 576) (by omega)
            simpa only [show 576 + (j - 576) = j by omega] using h
        · by_cases h5 : j < 704
          · have h := every_spec witnesses_640 (i := j - 640) (by omega)
            simpa only [show 640 + (j - 640) = j by omega] using h
          · have h := every_spec witnesses_704 (i := j - 704) (by omega)
            simpa only [show 704 + (j - 704) = j by omega] using h
      · by_cases h4 : j < 896
        · by_cases h5 : j < 832
          · have h := every_spec witnesses_768 (i := j - 768) (by omega)
            simpa only [show 768 + (j - 768) = j by omega] using h
          · have h := every_spec witnesses_832 (i := j - 832) (by omega)
            simpa only [show 832 + (j - 832) = j by omega] using h
        · by_cases h5 : j < 960
          · have h := every_spec witnesses_896 (i := j - 896) (by omega)
            simpa only [show 896 + (j - 896) = j by omega] using h
          · have h := every_spec witnesses_960 (i := j - 960) (by omega)
            simpa only [show 960 + (j - 960) = j by omega] using h
  · by_cases h2 : j < 1536
    · by_cases h3 : j < 1280
      · by_cases h4 : j < 1152
        · by_cases h5 : j < 1088
          · have h := every_spec witnesses_1024 (i := j - 1024) (by omega)
            simpa only [show 1024 + (j - 1024) = j by omega] using h
          · have h := every_spec witnesses_1088 (i := j - 1088) (by omega)
            simpa only [show 1088 + (j - 1088) = j by omega] using h
        · by_cases h5 : j < 1216
          · have h := every_spec witnesses_1152 (i := j - 1152) (by omega)
            simpa only [show 1152 + (j - 1152) = j by omega] using h
          · have h := every_spec witnesses_1216 (i := j - 1216) (by omega)
            simpa only [show 1216 + (j - 1216) = j by omega] using h
      · by_cases h4 : j < 1408
        · by_cases h5 : j < 1344
          · have h := every_spec witnesses_1280 (i := j - 1280) (by omega)
            simpa only [show 1280 + (j - 1280) = j by omega] using h
          · have h := every_spec witnesses_1344 (i := j - 1344) (by omega)
            simpa only [show 1344 + (j - 1344) = j by omega] using h
        · by_cases h5 : j < 1472
          · have h := every_spec witnesses_1408 (i := j - 1408) (by omega)
            simpa only [show 1408 + (j - 1408) = j by omega] using h
          · have h := every_spec witnesses_1472 (i := j - 1472) (by omega)
            simpa only [show 1472 + (j - 1472) = j by omega] using h
    · by_cases h3 : j < 1792
      · by_cases h4 : j < 1664
        · by_cases h5 : j < 1600
          · have h := every_spec witnesses_1536 (i := j - 1536) (by omega)
            simpa only [show 1536 + (j - 1536) = j by omega] using h
          · have h := every_spec witnesses_1600 (i := j - 1600) (by omega)
            simpa only [show 1600 + (j - 1600) = j by omega] using h
        · by_cases h5 : j < 1728
          · have h := every_spec witnesses_1664 (i := j - 1664) (by omega)
            simpa only [show 1664 + (j - 1664) = j by omega] using h
          · have h := every_spec witnesses_1728 (i := j - 1728) (by omega)
            simpa only [show 1728 + (j - 1728) = j by omega] using h
      · by_cases h4 : j < 1920
        · by_cases h5 : j < 1856
          · have h := every_spec witnesses_1792 (i := j - 1792) (by omega)
            simpa only [show 1792 + (j - 1792) = j by omega] using h
          · have h := every_spec witnesses_1856 (i := j - 1856) (by omega)
            simpa only [show 1856 + (j - 1856) = j by omega] using h
        · by_cases h5 : j < 1984
          · have h := every_spec witnesses_1920 (i := j - 1920) (by omega)
            simpa only [show 1920 + (j - 1920) = j by omega] using h
          · have h := every_spec witnesses_1984 (i := j - 1984) (by omega)
            simpa only [show 1984 + (j - 1984) = j by omega] using h

end PrimeCountCertificate

open PrimeCountCertificate in
theorem OMA.solution : OMA.R_oeis_a237712_R1.H1 := by
  intro n hn htop
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 6 := ⟨n - 6, by omega⟩
  have hw := witnesses_ok i (by omega)
  obtain ⟨hk, hp⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hpos, hlt, hx, hbound⟩ := of_decide_eq_true hk
  exact ⟨witness i, hpos, hlt, (countAt_spec _ hx) ▸ (smallPrime_spec hbound).mp hp⟩
