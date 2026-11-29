import OMAReductions.R_OeisA262403_conjecture_3_R1
import Mathlib

/-!
One witness prime is recorded by its offset from each triangular number
T(1), …, T(9999). The kernel checks the interval bounds and primality.
For large candidates, primality follows from coprimality with a fixed
wheel. The kernel checks that every possible small divisor shares a
factor with that wheel.
-/

namespace OMA.TriangularPrimeIntervals

private def trialWheel : ℕ :=
  0x4ea4d9f949a7d0035561793d9cfc8fa1099a87a9628ca9e07449278d7553dc64230336a7025a9a6741ce9e8256e1bec632a2f12063b78f72723f6fe5a2b691bca263cd7ac404ee0ca8ecddbe5654faacee753403cf9ab95b0481495925c6f7bdfdb533ba55ffecabcaeede9211e331d2ab446ff6c8275ef9f8a3c3a38aef0c2eb6d841051e9fb00dd1a20db16be92628b3875f4a4336ffd1bbc4a4cf1bf48bc5348e248e63c0bba5535ca2aa5b59e63eeb90e4ddbb69fda56a6a46754c7212b8b475b76c19a5bc01e472a8c054cb6ed190ac3bf84ba423998cd6e826fe01c35566735f8504f6044d8951f3039afb3c8eacc670b3f672d2b5617450e16f575743fd876af7599d39eecbea6b365401c1657cbc654e56e6122a5c8f634eb0566b60221eb63f81565466169b07a59a6e460394524ccf97cece7d77730e59da14190242d5c09b71f647019779b4224c09622b76d75c8dc96467b1f151c56e553075611a737f57952b2f745f19879846481b98ce42f4fa1470cee56671c3d92a950daec7cbc3c91b7ec5ad8edefd13a686db654bae2ed6a982d9a12fb7056d97c22cd537fccbcb71c503d688653c2e4b1b3d4ecd3f9161f772e0a2498b80ccdda2eb4e3c6baa563ecf495d708c88bc2f77495515dbb7582531c1b013fc0492abdf6015e28f7a8a24adb88885d2cd747687a53256f308b47ca3b71771e075a54e14c9bc533feee0b506823208d6a92a465a172f4ab5639e0e8de344a59b6dd9bc09d932b12d9a7447b53b28de47f1bc63cc7e5f194d5c88f99438e51a67c2dfa2279798dd6348f1161c3b14ea36bd789dd069302d198ccab05b55e437e0c1746d4764e83e99751929a0497c4cdb109b3a1463eeeeb599e8755aa66015d6e91d6ad2104dcf1bcc389e3665812803bf031606356d0f5640fb497f8c0b6593d9429665ed6a97ba029c6ca4afecb915852ce2a28f8d0478d28373b66e0f19adf09a6f69abd93bbbfd0153cdf914fea6c39f73d17eac1a64eb26500b8068e881cc4ccc73ad9b0b70eebbcdc4cfbf30ea04e03f2b6be76f62426ae0ba6a9dd7a8e33c66d921420fa9958979a6986f6db17cab42bc5a030241a29d2548f75ad42e9d499480aebe689b4a0252ca800292d5e0ee9c820d2cd352a9f4561c6ebdd26dc56ef04b13200c44907631671440dde1d3355a56896e40224f9cbe3865f0537c40e2f7a40f83506d74e94e331594ed9fc739dc210e326850e12beb9a8a704f752b9acf935d618f07e39814b5fb4ebd7b44f5168ad6a1fd9880713def05d9f47ffb0c343ed92aa149a3808e6659a7c482f24fae4a63d4bf51eb985f2a10e81a6f34fa4997f07d0964e7e48d64fd4a590f21eea48b54ddaaa52f84098b071e7622a06c88d4627b09f5d60cb36cbf75ee398162ef9ca51a2642075c7994f672a4609c52040da99e304e00c0d00fea64e6862b35a641bb41be1037790b19760bd61dca0333cfd211964bf8c36e4a46e6bda85412aeec9d691b2b2c9de0b89753df4361c6c52a03512de25a79d42405d18e9ef108c8ba101aadf4a2b55c55681151df4033f08c795f42da388080647eb5002faa594a2ca2bf0da4abf5f4355e33c18f12e4b462e0b8de60be183ca784b0f9e8f6656c2fddd36c12b4f87d9125fdec00b2b3f2dcc3bbed893aea4a9f6b1d97cf72798f915468d4e4bb18a855fca7f3115930acae96e6eaae6efca7819fd1c9d4d4cde5eb87ea454e81a423be65e364d0818a00029073e32194c4bb1050f29edd97c48e

-- Each numeral stores up to 128 offsets in seven-bit fields, least first.
private def packedOffsets : List ℕ := [
  0xe4c402063420c2e2c3040a0c408020440c16046041664402020450602048020a3c2020214a040214202160c10802041060a04902020c1080204a0a021c504020c10206041040a043040204202021c1060e042021a0c10406041060e042020204104021c106020420202041020204101,
  0x1a1c80a0a0420e0a0c4023644406021c308020c70a0614404022c30e26045020e0410a161c3104604110020410616042160234404062c10a16142022204102021c20616043080a04102021c10402046020e0470212044060a1c2020a1c20202141041a1431a020c508060420c0204302,
  0x262ce1a3e24104020470a021420e0a0c402020420c22045041a1c802021481002143080204202061c5041a4c2081a0c1020604406228c302020c1080234210261c8080a04b0e2a1421e16046040a04d1612041060214304020cd02024c1280a0480816041041e4c50602142140224108,
  0x3a04108028c1100204202160cd0406041100a642040a0c116024440a261c30a1604102127cd060a04502026420a027cd06167420a260c1021e0440616048020204404021c1060204202020ca020e1440c020461a0e0c216061c40c024c6020e0c5020e0451c024cc0a023420e1a04406,
  0x1204104021c60a020c2040204a222e0420226245041e04b062694b020264b0202045060e4430a0224d021e1c11216145160e0c208020441c0e046140a0422c0614a040e14308020570a060420a0204304023c108061c5060e048083e1cb081e2c1060a14802220c420021c8100244308,
  0x220431a023c20a021c418227c81c0a04104064c4042214214020c10e023420c0a14304320c4081234424221c304020421032442060e04602021c8164244106460420202041020604a0402142260e04404067c70c020460e2204102061c506024c90402242020604404022c502263c202,
  0xa0c10212a4706024c8040e0d108024480a0e2c8080254404021410c1a04208169410a1e0420a028c2020a04402021c40c22045080a2472802144041a043200e3c516064410402a43082604d0236744041a04302020440406341063e14304020c1021a142060e1c908164c4142a04406,
  0x20420c0e0493a0e04802021c7041a745081694202021ca040a042022e04202022c504021c302229c40e0e1c7060a043041a0411a061421622446041a24116062cb0c0e04610020470a024c106021c2140a044080e2c51602048100e245101a4410a0a2c8023e04e02063420a2e1c504,
  0xa5cc080a0411c0604206227c304221c1080214e180a2c502021c71c1a5c4100a1c21a0a0510202041042604802026d3043e2c1120204b021a34104067c41c1a4480a020c20202144120a4c6044a0420a061c1041a04b14261cd080e0410c0e1420a260ca2c062c20c0a042040a0c10e,
  0x1a045101eac206021421c0e2440e021470c262c828163410a021440602643044a04702022c1040a1c308260c11a2a14d040214302020450a0e041420a0490202241041a14d2a0e354080a241101a1c10402043020e0c202062cd041a4d20a0a0c208022c80c0e4450a020c10a02a410c,
  0xe041182e145021634b0a36442060a043020e2450406042063eac90e020cd160244b0c0a7c508021ca020e4ca040eac90a020cb021a3440402148140e0c432024470c521c6160a3480e262d11c0e1c60a4a7c208263410c1a5c302263c80206048280204b02463440202044100e4420a,
  0xe1d5022e0c8021a2c1061644208022480a021c112021550e2224516060440c1a043042e0560206144040e8c61002059020e04406024c80a0a0d102028cd0c0214308020c110322cb10325c226024c102021c2282234514564c40a023410c2e04b022254516021c8040a042100a04716,
  0xe9471012041183e4d51a0a0470e06041040214502020c104060414826342263e0c80e121421c3e34b040a0c1022604b1216043020e04210062ca040a04614163c4043e8ca060204316021c1087eec20a0a1c304162480236044064a04504464c1023e14110022c3081a0ca2606a540a,
  0x2042060e4c5162e0440a0604110167431a023c2041e5c110222d7082604e041e2c70a0204322027c108061530a02345041a0c128061c10c1614e1a02042020e34a3a02443260264b0e3e14806621c9081a7c10a1e4c21226042100a3cb1c021c41c02048080e041023e1c4042e14602,
  0x262c304326c10802051040a1460202042021a353041644b020a3c10406341360215108024c5081e2c1161644204023c102067c50616045140e04b08125c10c220460e160c214124410a020430a0a04208020410c0e14f0a164c10e3204216021cb020a0c1040e142062234508021c402,
  0xe4c5041a94d06161c60a02044143e04d060a4c3020235d1a2a1d3102e048023204b024a1410402148084a1c108324420a1a452020234b0236047102e4461a020c1080614d10221451c0e0c408024c50616046020a0c710367440402042021604a2e2a3410a32652080eacb04021c50c,
  0x21cb061a2c2040a0c1020e0420c0e343040a24414071c8122e14b040e04802260451c0a2c9020a6c70e1a2c41c3e04510160630e0e04112025c20e0e24a041a144343e0571c320c202061c4180a04608023c2520e44a100a2c3020af41020e04106022c51c0e04b0a32051060a2c202,
  0x22c21c220c12602742061604604020c12c027c210027c3080e4d1021e8c4040214608221c208421cd042e04314320470e4a04a0c1a34c0a1a24808060440c2e043040e3c11a0e1c20a222c308022440202142063e049041a1ca26121c404221ce08260cb042a34a1216142163e0453a,
  0x160410242745060e1c510025410e2a3420a1a2c61c020480e068c41e564c5040a0c2021e14122020430422348081a0411c1a04610161c126065dd1202042020e6c504563410c022c6020a241163e64828561c808224c20826bc10402146041604208060410416048023a1c2220634e06,
  0x2441104aa43161acc102022c406221420a761c8041e04b060a042023204108127d41016345080e25a0a1a2c7062274602025450a2604104021c30826342020634d04021451a560ca04067420c162c22e0e24502025c20a1635a04160531a1e448040e14302026c8021a345100a44210,
  0x22046020e0420a1a2c106021c2020a0421a1e041123e8c30a1a04108324c106027ce102e24402061c510020461a1a0c108025c7060a4c5222204414021c40a160421c0a3c1020e8c51276042023e04508021c40a021c20856553084a0450c225c5040204110068c104022d2201ae4408,
  0x1a0c110028c21c0e04f022e645081a341182e1c8080a0cd040264a04261431c020410a0e3470c02a48020e0c416021c40a02054220e047083e442100a2c50e020d4101a044100244c1a2604b1002141060264320520c104060530c0a34c0202044340e04206161d40e0e4c116122c110,
  0x2bc7121a2c60e1a242161a2c4062204f082e04216024c40a023463a023c80206341040204f14267c504023420a2604c020a0c116060470a0e4451a2e1d10a025c1060a34e080e94216121c41c2e2c20a5204d02022ce060e2d7083a24a0e020421e0214c043e0c102068c41e161c30e,
  0x1a2c3040a04a1a125ca280e7cf08022440a1e14410220451a161c41c06045060e94326460cd0e062c41002145161a0c108062c71002042020a54d02071c2240e34b04160411a121c1044a2c3040204d1a06741060e342080a0ce0832144246adc202021d40e020420c3e1cc020a24402,
  0x3e0c10e0e4c70c0235a1c3e0c410028c70a0e5c608020471412041100a14816223c5080e4480a0244b021a0c4040634e182604202261c13a327c4102ea48020a04e02365d110161c510160422e061ce040a648087a0440202445060a1c2100a1cd023e0440c3e1c808023410a0e44106,
  0x2a5d0161604e1c2224510021d72a160431a020cd0406042062234804221cb021a04104020461c2204502027c804022ce020a6c1201a145060e04314220450e0e35d0a46346040225a0e0634d12222c304020c1080214116021490e3a54708022d0100a04b1a02644201a644240e0420a,
  0xa0460a020c1041a4ce0422d481c0e0c5041e04b102604202224c802020440c022c6040a4c4022a04710160450e261c5021204518222c308263471002048060ef420a02041041ebc80a567c8020a0c808022c40a4a446100a1c216120410c464c3023a04e160e9410a023430a0204702,
  0x2e04d14264441002451020205d0206341060204910221c404023410a0a14908229c104368c40c263431c320c4020615f1832048100eac71602054042e743166a8470202345120e5c8020204d080e4411e02146201a0ca04121c50c16046085e24d26061532a3e04b205e0ca28127c406,
  0x122cb220a04f103e056023e7c51e1a44202261c210060480402042140e4c1083244d1e021c604020d9023e042061a2c3040a4cb08325c20c32343020e6470802041181a048022e05a02060500422a43141635010021c70c0a2c6080a0c11a02168060e0460a0e0480212042043e14502,
  0xe1f2040a0c20a1a7c2061a5c61c020c2022aad41c0e442160a54802365c1062214508165411a3e450060a1c80e0a24b10061c81c022c50e220410202147041a14816021c502022c404021c30a0234d1c0e04404161c5021a2410a0234710022c2081a4c10236144062234504222472e,
  0x24c50212042100e4c80a926c40a02147180a045160e04408020480a0a04202020c202023450c3a1c3163a0c114060440a2644310520c4040204a06220431c0a241080214d1816146023a3c7102a0411e0e943022e0480e0234b0422049085e1c80a1a4411e0a2c6080204a162a2c20a,
  0xe2c1107a6431002241082a142063a0461a0a8440202041100a5c602220e02012048060a04c160a047040604410021c21a16044040e1d10c264523a2e0cd1a865c712022d2040ac4e081ea42100e2c302226c4020634836021c3140a64108067c10c02043080e34104027440c1a04816,
  0xe1c21a220c52c5604b060a04308160501a0e1471e025c60a224c4288a0441002043020e1cd1606944042f6cc08160cd1c0e045042614302220451a024470632942203e0c4044234706161ce1a0225110021440432746082204220062d31e02448260a04d08024c10402142142204d1a,
  0x23c10202644240e2c80a22ac1080e042060a14304460c404420420c0e2c90e0e0d6160204210224c6083a0471c0e9410416ac3020a0c40406144161a2c9021a34414065c11c53242020a04e160e44416021c3080a24e1412147046e14f0e0204402121ca220204208460c80e0604810,
  0x244e060e4c2083e5440e361450c02145021624a04024470c1a6491016557041a04d12022cf04162420206142041a14b0402042023e05712022d5023e1c104067c51c0e2dd160e0d30a1e2c7101604802220c50e262c224024c80e020c41a022d1040a4c5021a04714361c1063e4420a,
  0x24c6040e3c228122cd040a1c608026c2105a4d0041644c2e260ca080e1c20c162cb022e34108261421c5e34b04160440a06042041614e3e0e3c202662c40a327421a3e0c2043e1412e022c814221c14c1e2cb1c3a14804020413a2a14e0c1a045100a04414120481c0214902220c408,
  0xa54b02065e5064a1452e1a5471a1a4c1063244202620c1341e5c1041a152081a1cd0a4a04b0a0a142080ac451a020421002443040a7c114121c1040a0630e0204a0a021c106222c208021c1021adc5061a0420a0204b4a1a44b0a26043080a04b04061c51e024cb100e0c70a0264b22,
  0x4a1441e022c6080a0c70a061440c0e34b04163cd142634404021c3262e3c1042a04d0622043160e0c4080604706161c6021624404021c40c160480e0e4c4102614b103e04602220c7021ac4104567c30802042022a3450426643023a045083e4420c1a1c804220cb0412342062e04b08,
  0x1606602464c5021a0421c2e045080aad110020420c0234616166cd080234a0a16042022e0c2041a15c061a1431602048081e34110461c808020410e0e142069204b1c020c20206042220a045081a0c50802744280e0421056047020e0410c021490a0f2481a02444120a04608160c53a,
  0x261c1266e444300a44208220500826142120e343102e0ce101a141060a2c31a0e1c22e1204a2816ac2020a34e041a64d0622042641a0c10a021d60626055080204804261470c4a0450a2204214028cb18021432e0e0c20a0e5c1180294320520c83a060480c26143020e0c4041e4c11e,
  0x605f0c220451a261ee0e02041061a8c6023224a1002054062234f14229445c261411222f46100e6c4024a041061a04902263c816062c4100ed43081a6d00e1a0410a16f4c0e0224404027dc0a0e048040a0c11012342340e14b10563c4020e448120a442081604102025c1040205b08,
  0x1a04b1a0a1c1021e144181a1c202020ca08064c1121a14e0422b440e0e44e12567432e0e0410212048160e045020254d460234e1e3204c02027c1202a144040e145282e9d4083e1c1103eac2020e0451a1244d12224c30a160c8080204212221430e3a0440a1334d12325c314021c210,
  0x1a0481a024410a3e4cb0226347041a1454c0e7cc0202f452e1a1cb06161420e023c1020e5c70a222d7080a04102061c704026462222042080e7c5040a343023a0412c0635c063a14c144a7c1081e342160a0480e0e0c50e1204406224c5080a24802021410402043082694a0a0644118,
  0x12347240214f021604208020530422ac314160410206d452a2e44f022204d141a1d33a0a1c6021a0411a269450602343384624e081e344220a7c9043a0c402622c5040e4461a560c1042a7c1043a049021a0c5040204112025c3040a04516021480c1a1c3080a0c10a321410c024ce04,
  0x161c30a0324b08034c118322c504021c402060411e321d50a021c40e0204b06160421a0e0ca1a561cb2826146380a4c51a062c5062e44f3a0e041081e442040e8c304167c4020e34b1e0a4c30202acb084214a2a02142020e2410806044100a14604567c5020e1c216224451a320c808,
  0x20c8020ebca12264490a460441a3e047041a1492c160c2103e0450a464462602353026ea4d161a0481c2204104424480c16043021a244080664e0c4a94804021c4102604216225c610020c40a121d40a022c916260c208022c5042e1c31a2e0ca0a1e04812022c8024a0451a1a1cd0c,
  0xe460061614c22020c40202bc71e029432c2e1c8083e3441622346020204d02022cd04020420802b421a1a2c534027c5144a24108021c70c26143260e34a02127c20c0e1c31a22847023e042042e145042264820063411e0e5c3202654402424c1521604814160450e060480a0234308,
  0xe14302222410a021ce1e2e3461632244161204a061a4c5100234e10027c4040e2c30826042144e44118161c30a0a3cd10561413a0204c022e1c40e1e4cb0c0a04c101a0c104024420a02bc90e2204816021cd40022c902260cd10124411e0a74b0816ac1160234104261d1160204408,
  0x56341083604404521cc1c220c4042a041640a5c2080254d1612144060eac9080204e3406141180ac4502223c50802341102244208767c208562ca06020431016348105a044100244602164c41c1a14406024551c028410a067c2060ea45043a1c70202bc1062e34602160413e1e2c106,
  0x204406167c2140a044106e2cd342204514520c104067410a461c91002045020604a24223430416244022a142040a4e7026284a1a2a4c1100a5c33a1a55304065c1061a045024a044040e1c1062e44208026440402144121604b0e0e0c10806048101a2cb08021c202022c5120e2cc0a,
  0x22cf10023c8142a053241a2c314263c1040214d062e2c2020e245041a344060a1481a2eaca02062c40a260430e160cb162a6481222046163e1c5207a2ca0402d430232dc21a4a04810222cf1a0224d0e4a44e12025ce045224102021420a3a7450e462440a02642060e14908032470a,
  0xa0481c030c11022a490e3a0c410124410a031c6080a3ce02060480c0e2c2020224a08324cb0a02443041604102128c50c2204e0e564cb08065ce1c02146041a0c43202044180a34608020c4020604110221c208160c51a0244724022c8102e044081204506220491402041141214118,
  0x60420c22a43083e25d0a061d0421605d1a22042020e4481c022c3261a34702064c42222045104a7c50e1a4cb0c3a143020e24408021480a2204808220440a02651042204b16261c2140234d040a2cc0216641020e04416261ce0a020c422060470c26143160a4d9041a1451e223461a,
  0x2605202020441a0e1441002043082f0c20a562c7040a046023e0560226f4d040e4c210020d3080e341160e14e161a94408067c10602148020a0c108060450a227c50a0a1da161a041063e061043e04a020e1c10416342023a6c41a022c5043a14e347a0c510025ce12561c21a0234502,
  0x20ca0e1e7410a025c6046a25d080e5c206160430e0284202021411c0a1460e027c50806045180a5c620027da020264b226235b140e0c10e0e5e20a1604608163c5103614e06021c5223e1ce020604204227c304020440a0634d060a2c30a2e0cd081e7d016021430a020c40e060410c,
  0x264d16160490202041140e5cd06327c2020a0c40e1a1c51c164ce080a04b1612647060205702021c5084ed41100a1c81c3a0420232145060204c0a021c114067482802043048e0c526021470a161cb081a7cd0a1e0410c0a3450802345081a44104022c926323c204064c1100e8c232,
  0x22cc0a021cd2c1e7c424027c3082e0410e0634210326430e020590206aca1e0e04904020c708022c1183274802260c514061c80a0a44602026d602364c11216445161a0451406048123e44b087a0ca10020450a0e4cb0a1a042141a05d060a143100e042160e34e185e0421a2e64116,
  0x220ca02262c41c1a342020204720064c50c0204e16020c110061ce122e34610220c40242144062e04b0a0e94702062c11c3e143042234410061c406020481a0a042083274a063a1421a02248041e5c20616042040a241220e44206021c914020c20202447160a045020e0440a3e1cb04,
  0x614d040a7c508020c2022a4c13a3e451020b244160ea41103a14e14761c50a021c20a0af43020a24104022c2064a1cf04024cd261a8cd160aa43162234544061dd04024cc08260411a0604b061a5c2205604d0a062dd0a0214e022e0690e36444161a455040a04b101e1ce065614304,
  0x204608d60c70232d50160e1454a560ca0a062c11e02bd510026cb021a3440402442023e04d0806ec71e021c2100acca2202042161b6640a0a04102065cb06022c8022e542020e1c10a0a043162e1c4080214406227c510162411c364420c561c622020c1100635c24022cb080a04d20,
  0x222411a022c7120274514021c20a1204b2e1a14e0e169421006459060a0433862942042a0450616043082234a0e02041163204c2c320c822060420a0e34314020d302126471256045083e3c214124450a1b6c2280a1c702322c824224522e020c80e3244b2e168c31a0a24b02065c516,
  0x321c10616146100a344081a04d16261c90a160c4021244d0602043080e0c208023481c0af4216160d64442144042264202161c10e023441c2e1cb02020c10e120480c265c81a0a4c11006441062e145040e56002022d0180a34b16260410e02145120214308020410866bc7120214202,
  0x2636f0222241041a1c106021481a020d3100604d0c0ec453216044320614706220451a261c2022604a060a04b10567cd10060440c1a1c20856541040644b0a0a342020e0d002068ce2a1a2c6142e0c402561c804222c604223420a0234118027c3080a3c20806050061a0430a0254104,
  0x7a041080e8c1223a448203a1c50842bc206321cc021654804020421e3a0460a0a7cd02127c110166491a1a34250120440622746142e0c8080616c125214c16020c5220e5c2060a44e1a1a3c108021c8100e2c3040a7c11602147101a0483e2264734120410a4604314320500842c441c,
  0xe2ce120a4c2162e1c1041a5c12a02049085e2413806050122e14b02022450e1204406227c80a464c21012041240e14b0202cc7021a2c8280a048160a04410028c13002dc20a3e041040634716163480e0e2411612adc101a0461a320411a1e0412e0e1430e166600a06741102e1d210,
  0x2043042e54a0a0604d06023460a0a3440202350220e14508022440a1e04d120a042101625d082a14a0c164c53a220c70212048040a043023a04d020204a0402f46023a3c8080604d06761c5020e0c8223e3470a020430802241020604706221c9040a1c402021c20602ec316027ca08,
  0x2225028063411c02046080e7c202021c5040244608021c1160234112221cf624a0cd0e1a044061a94b0e020c82e06442063a3431c021ce0a123421616146106a0441c0e1c5040a342160204102421441c26048140e0cd04322c10c3e1461a0a7c10806ac2121aa4608169c4081a44206,
  0xeac206022cb042204216120410c0e043042e0c51012041102e44202260c1020214404221cc02029c40a021cb1e3e6490216cc504360470a624cf140a0471002942104a4c6021a6c4144f4c406025c60a561c2223e5ce06021431a0e0cb081e7c40c26142100a2410e0e048120204314,
  0x3a04608164cb16367c50a1604610221c7024e05a180e043044a048460274a043e7d1162e042020ea4804161433e221cd221e0511e3214204220c4041a7c21c16945140a1c702026442e468c810263c50212d44125604908327c2081a2c406021420876045081e7c10c0a1c32c023413a,
  0x2634114360480c0a1c3020254104020420602343100e4c116024471c22145101a3ce64021ca040a9431a0adc202067c5102634e3a1a24110365c7060a1cc02223c10e122c410025c3044a0ce08063530c16145040e1c26e061ca1c0a442082e1c1043e04110b68c2143a84a1a7e5c20a,
  0x22c404220430202244041a5c4120a65d165205304021470a029432832248345aa4816221450e020420a0644d18162cb0a0204410020450622043160224d2e0644816161c804020411a0e45d0c225c31a0a0c202061c104025c6020e3c2084244d1c025cb1626547020e341043a2d102,
  0x21c6020264d100e4cd10221c3203a04104021c80c7a1463a020cb0e067d3063e34f085624e26028cd04024c5100e6c408025c40a0a06702321ce0406ac1040e1c8022e0480e0604b2802151020a241022a1c224021c50e02044021e1c7180204804020c80a3e04b06221c2080a3cd1a,
  0x220ce0a065d0043e3570226042027a5c1042e342082624d081e4c1061a148163e04108060511026bc604024c71a5a04204167431002044020e34d1c22046263e0c70272041180e1420a167c404022c4060204608320443a1a44812027520e1a4c1023e0440602043043a347084a05704,
  0x3214d0c462cf02163c2023e041101a4c3141a04420063542a16145080e0c808062c446321c62c16044264a0440c0e3571c0e0c20a1e2c70402046021a3c7141a7c404024460216350100635f120234302020481a061c11002ac31c0e0c5040204834024c3043e2440a06441302e5d216,
  0x1a052081a047261a1410c324c302020cd02024ce0a565d5142e341020204d063e145102e041101e04b343e2cb1c2e0cd020e1420626ec30e0224b141e8d6180e2c60e260c52636741100e4c2080a54402060412e4a04f02163410a02344100a042440e341020604406221c9260a0d002,
  0xa04802025d73a02343041a2440212048121a4c30e220c408021c5182e742162e1c11a322c5060e049260204d04022c1162e148080204a0e262c51c8e4c51a0a047081244d0c0a14f0402342160604512221c80a320c20e2a7c122522cc023a041084a0420a0a4460202fc116060540c,
  0x2042241a34604320c1221ad4a0c0e4570a0a0531012447041614516261c214022c418c22c608026c20e06d4a163a1c302020c114064c1060214c020a044043e1c50c0e748100a8470212041186a04604172c402062cb0a0e1d11c3eac102061450c0264232260c4040604130021c208,
  0x2e142020234108020411c267c3020a0450e061c2061a2cf040204202021d6160a049042e1ce1002ac40a1a0460802041041a153042e3432802050041a2c10c161460822fc404267c81e2e5c8044a1c11012448120e4c5081a7c7020e04412160430a2e642040674a1816043024a0d426,
  0xa4518022c2021a8422c9604112
]

private def checkBlock (accept : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => checkBlock accept k && accept k

private lemma checkBlock_entry (accept : ℕ → Bool) (len j : ℕ) (hj : j < len)
    (h : checkBlock accept len = true) : accept j = true := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases he : j = k
    · simpa only [he] using h.2
    · exact ih (by omega) h.1

private def wheelEntry (b j : ℕ) : Bool :=
  let d := 128 * b + j + 2
  if d < 7072 then decide (Nat.gcd d trialWheel ≠ 1) else true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock0 : checkBlock (wheelEntry 0) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock1 : checkBlock (wheelEntry 1) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock2 : checkBlock (wheelEntry 2) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock3 : checkBlock (wheelEntry 3) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock4 : checkBlock (wheelEntry 4) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock5 : checkBlock (wheelEntry 5) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock6 : checkBlock (wheelEntry 6) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock7 : checkBlock (wheelEntry 7) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock8 : checkBlock (wheelEntry 8) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock9 : checkBlock (wheelEntry 9) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock10 : checkBlock (wheelEntry 10) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock11 : checkBlock (wheelEntry 11) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock12 : checkBlock (wheelEntry 12) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock13 : checkBlock (wheelEntry 13) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock14 : checkBlock (wheelEntry 14) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock15 : checkBlock (wheelEntry 15) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock16 : checkBlock (wheelEntry 16) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock17 : checkBlock (wheelEntry 17) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock18 : checkBlock (wheelEntry 18) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock19 : checkBlock (wheelEntry 19) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock20 : checkBlock (wheelEntry 20) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock21 : checkBlock (wheelEntry 21) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock22 : checkBlock (wheelEntry 22) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock23 : checkBlock (wheelEntry 23) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock24 : checkBlock (wheelEntry 24) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock25 : checkBlock (wheelEntry 25) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock26 : checkBlock (wheelEntry 26) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock27 : checkBlock (wheelEntry 27) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock28 : checkBlock (wheelEntry 28) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock29 : checkBlock (wheelEntry 29) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock30 : checkBlock (wheelEntry 30) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock31 : checkBlock (wheelEntry 31) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock32 : checkBlock (wheelEntry 32) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock33 : checkBlock (wheelEntry 33) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock34 : checkBlock (wheelEntry 34) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock35 : checkBlock (wheelEntry 35) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock36 : checkBlock (wheelEntry 36) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock37 : checkBlock (wheelEntry 37) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock38 : checkBlock (wheelEntry 38) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock39 : checkBlock (wheelEntry 39) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock40 : checkBlock (wheelEntry 40) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock41 : checkBlock (wheelEntry 41) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock42 : checkBlock (wheelEntry 42) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock43 : checkBlock (wheelEntry 43) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock44 : checkBlock (wheelEntry 44) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock45 : checkBlock (wheelEntry 45) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock46 : checkBlock (wheelEntry 46) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock47 : checkBlock (wheelEntry 47) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock48 : checkBlock (wheelEntry 48) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock49 : checkBlock (wheelEntry 49) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock50 : checkBlock (wheelEntry 50) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock51 : checkBlock (wheelEntry 51) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock52 : checkBlock (wheelEntry 52) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock53 : checkBlock (wheelEntry 53) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock54 : checkBlock (wheelEntry 54) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem wheelBlock55 : checkBlock (wheelEntry 55) 128 = true := by decide +kernel

private theorem choose56 (g : ℕ → Bool)
    (h0 : g 0 = true) (h1 : g 1 = true) (h2 : g 2 = true) (h3 : g 3 = true)
    (h4 : g 4 = true) (h5 : g 5 = true) (h6 : g 6 = true) (h7 : g 7 = true)
    (h8 : g 8 = true) (h9 : g 9 = true) (h10 : g 10 = true) (h11 : g 11 = true)
    (h12 : g 12 = true) (h13 : g 13 = true) (h14 : g 14 = true) (h15 : g 15 = true)
    (h16 : g 16 = true) (h17 : g 17 = true) (h18 : g 18 = true) (h19 : g 19 = true)
    (h20 : g 20 = true) (h21 : g 21 = true) (h22 : g 22 = true) (h23 : g 23 = true)
    (h24 : g 24 = true) (h25 : g 25 = true) (h26 : g 26 = true) (h27 : g 27 = true)
    (h28 : g 28 = true) (h29 : g 29 = true) (h30 : g 30 = true) (h31 : g 31 = true)
    (h32 : g 32 = true) (h33 : g 33 = true) (h34 : g 34 = true) (h35 : g 35 = true)
    (h36 : g 36 = true) (h37 : g 37 = true) (h38 : g 38 = true) (h39 : g 39 = true)
    (h40 : g 40 = true) (h41 : g 41 = true) (h42 : g 42 = true) (h43 : g 43 = true)
    (h44 : g 44 = true) (h45 : g 45 = true) (h46 : g 46 = true) (h47 : g 47 = true)
    (h48 : g 48 = true) (h49 : g 49 = true) (h50 : g 50 = true) (h51 : g 51 = true)
    (h52 : g 52 = true) (h53 : g 53 = true) (h54 : g 54 = true) (h55 : g 55 = true)
    (b : Fin 56) : g b.val = true := by
  fin_cases b
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55

private theorem wheelBlocks (b : Fin 56) : checkBlock (wheelEntry b.val) 128 = true :=
  choose56 (fun i => checkBlock (wheelEntry i) 128)
    wheelBlock0 wheelBlock1 wheelBlock2 wheelBlock3 wheelBlock4 wheelBlock5
    wheelBlock6 wheelBlock7 wheelBlock8 wheelBlock9 wheelBlock10 wheelBlock11
    wheelBlock12 wheelBlock13 wheelBlock14 wheelBlock15 wheelBlock16 wheelBlock17
    wheelBlock18 wheelBlock19 wheelBlock20 wheelBlock21 wheelBlock22 wheelBlock23
    wheelBlock24 wheelBlock25 wheelBlock26 wheelBlock27 wheelBlock28 wheelBlock29
    wheelBlock30 wheelBlock31 wheelBlock32 wheelBlock33 wheelBlock34 wheelBlock35
    wheelBlock36 wheelBlock37 wheelBlock38 wheelBlock39 wheelBlock40 wheelBlock41
    wheelBlock42 wheelBlock43 wheelBlock44 wheelBlock45 wheelBlock46 wheelBlock47
    wheelBlock48 wheelBlock49 wheelBlock50 wheelBlock51 wheelBlock52 wheelBlock53
    wheelBlock54 wheelBlock55 b

private lemma wheel_covers (d : ℕ) (hd : 2 ≤ d) (hdB : d < 7072) :
    Nat.gcd d trialWheel ≠ 1 := by
  let b := (d - 2) / 128
  let j := (d - 2) % 128
  have hb : b < 56 := by dsimp only [b]; omega
  have hj : j < 128 := by dsimp only [j]; omega
  have hindex : 128 * b + j + 2 = d := by dsimp only [b, j]; omega
  have h := checkBlock_entry (wheelEntry b) 128 j hj (wheelBlocks ⟨b, hb⟩)
  simpa only [wheelEntry, hindex, if_pos hdB, decide_eq_true_eq] using h

private def smallWheel : ℕ := 0xd2ad3fdadd5191c088c8b2b9c56

private def smallWheelEntry (j : ℕ) : Bool := decide (Nat.gcd (j + 2) smallWheel ≠ 1)

set_option maxRecDepth 6000 in
private theorem smallWheelCheck : checkBlock smallWheelEntry 83 = true := by
  decide +kernel

private lemma smallWheel_covers (d : ℕ) (hd : 2 ≤ d) (hdB : d < 85) :
    Nat.gcd d smallWheel ≠ 1 := by
  have h := checkBlock_entry smallWheelEntry 83 (d - 2) (by omega) smallWheelCheck
  simpa only [smallWheelEntry, show d - 2 + 2 = d by omega, decide_eq_true_eq] using h

private def primeTest (p : ℕ) : Bool :=
  if p < 85 then decide p.Prime
  else if p < 7072 then Nat.gcd p smallWheel == 1
  else Nat.gcd p trialWheel == 1

private lemma prime_of_wheel {p w : ℕ} (hp : 2 ≤ p) (hg : Nat.gcd p w = 1)
    (cover : ∀ d : ℕ, 2 ≤ d → d ≤ p.sqrt → Nat.gcd d w ≠ 1) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hds hdp
  have hdiv : Nat.gcd d w ∣ Nat.gcd p w :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hdp) (Nat.gcd_dvd_right _ _)
  exact cover d hd hds (Nat.dvd_one.mp (hg ▸ hdiv))

private lemma primeTest_sound {p : ℕ} (hbound : p ≤ 50005000) (h : primeTest p = true) :
    p.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · split at h
    · have hs : p.sqrt < 85 := Nat.sqrt_lt.mpr (by omega)
      exact prime_of_wheel (by omega) (beq_iff_eq.mp h)
        (fun d hd hds => smallWheel_covers d hd (hds.trans_lt hs))
    · have hs : p.sqrt < 7072 := Nat.sqrt_lt.mpr (by omega)
      exact prime_of_wheel (by omega) (beq_iff_eq.mp h)
        (fun d hd hds => wheel_covers d hd (hds.trans_lt hs))

private def offset (b j : ℕ) : ℕ :=
  (packedOffsets.getD b 0 >>> (7 * j)) % 128

private def entry (b j : ℕ) : Bool :=
  let n := 128 * b + j + 1
  let d := offset b j
  let p := n.triangular + d
  if n < 10000 then
    decide (0 < d ∧ p ≤ (n + 1).triangular ∧ p ≤ 50005000) && primeTest p
  else true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock0 : checkBlock (entry 0) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock1 : checkBlock (entry 1) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock2 : checkBlock (entry 2) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock3 : checkBlock (entry 3) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock4 : checkBlock (entry 4) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock5 : checkBlock (entry 5) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock6 : checkBlock (entry 6) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock7 : checkBlock (entry 7) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock8 : checkBlock (entry 8) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock9 : checkBlock (entry 9) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock10 : checkBlock (entry 10) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock11 : checkBlock (entry 11) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock12 : checkBlock (entry 12) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock13 : checkBlock (entry 13) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock14 : checkBlock (entry 14) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock15 : checkBlock (entry 15) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock16 : checkBlock (entry 16) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock17 : checkBlock (entry 17) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock18 : checkBlock (entry 18) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock19 : checkBlock (entry 19) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock20 : checkBlock (entry 20) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock21 : checkBlock (entry 21) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock22 : checkBlock (entry 22) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock23 : checkBlock (entry 23) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock24 : checkBlock (entry 24) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock25 : checkBlock (entry 25) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock26 : checkBlock (entry 26) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock27 : checkBlock (entry 27) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock28 : checkBlock (entry 28) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock29 : checkBlock (entry 29) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock30 : checkBlock (entry 30) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock31 : checkBlock (entry 31) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock32 : checkBlock (entry 32) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock33 : checkBlock (entry 33) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock34 : checkBlock (entry 34) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock35 : checkBlock (entry 35) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock36 : checkBlock (entry 36) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock37 : checkBlock (entry 37) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock38 : checkBlock (entry 38) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock39 : checkBlock (entry 39) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock40 : checkBlock (entry 40) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock41 : checkBlock (entry 41) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock42 : checkBlock (entry 42) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock43 : checkBlock (entry 43) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock44 : checkBlock (entry 44) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock45 : checkBlock (entry 45) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock46 : checkBlock (entry 46) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock47 : checkBlock (entry 47) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock48 : checkBlock (entry 48) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock49 : checkBlock (entry 49) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock50 : checkBlock (entry 50) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock51 : checkBlock (entry 51) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock52 : checkBlock (entry 52) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock53 : checkBlock (entry 53) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock54 : checkBlock (entry 54) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock55 : checkBlock (entry 55) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock56 : checkBlock (entry 56) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock57 : checkBlock (entry 57) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock58 : checkBlock (entry 58) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock59 : checkBlock (entry 59) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock60 : checkBlock (entry 60) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock61 : checkBlock (entry 61) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock62 : checkBlock (entry 62) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock63 : checkBlock (entry 63) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock64 : checkBlock (entry 64) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock65 : checkBlock (entry 65) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock66 : checkBlock (entry 66) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock67 : checkBlock (entry 67) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock68 : checkBlock (entry 68) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock69 : checkBlock (entry 69) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock70 : checkBlock (entry 70) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock71 : checkBlock (entry 71) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock72 : checkBlock (entry 72) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock73 : checkBlock (entry 73) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock74 : checkBlock (entry 74) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock75 : checkBlock (entry 75) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock76 : checkBlock (entry 76) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock77 : checkBlock (entry 77) 128 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem intervalBlock78 : checkBlock (entry 78) 128 = true := by decide +kernel

private theorem choose79 (g : ℕ → Bool)
    (h0 : g 0 = true) (h1 : g 1 = true) (h2 : g 2 = true) (h3 : g 3 = true)
    (h4 : g 4 = true) (h5 : g 5 = true) (h6 : g 6 = true) (h7 : g 7 = true)
    (h8 : g 8 = true) (h9 : g 9 = true) (h10 : g 10 = true) (h11 : g 11 = true)
    (h12 : g 12 = true) (h13 : g 13 = true) (h14 : g 14 = true) (h15 : g 15 = true)
    (h16 : g 16 = true) (h17 : g 17 = true) (h18 : g 18 = true) (h19 : g 19 = true)
    (h20 : g 20 = true) (h21 : g 21 = true) (h22 : g 22 = true) (h23 : g 23 = true)
    (h24 : g 24 = true) (h25 : g 25 = true) (h26 : g 26 = true) (h27 : g 27 = true)
    (h28 : g 28 = true) (h29 : g 29 = true) (h30 : g 30 = true) (h31 : g 31 = true)
    (h32 : g 32 = true) (h33 : g 33 = true) (h34 : g 34 = true) (h35 : g 35 = true)
    (h36 : g 36 = true) (h37 : g 37 = true) (h38 : g 38 = true) (h39 : g 39 = true)
    (h40 : g 40 = true) (h41 : g 41 = true) (h42 : g 42 = true) (h43 : g 43 = true)
    (h44 : g 44 = true) (h45 : g 45 = true) (h46 : g 46 = true) (h47 : g 47 = true)
    (h48 : g 48 = true) (h49 : g 49 = true) (h50 : g 50 = true) (h51 : g 51 = true)
    (h52 : g 52 = true) (h53 : g 53 = true) (h54 : g 54 = true) (h55 : g 55 = true)
    (h56 : g 56 = true) (h57 : g 57 = true) (h58 : g 58 = true) (h59 : g 59 = true)
    (h60 : g 60 = true) (h61 : g 61 = true) (h62 : g 62 = true) (h63 : g 63 = true)
    (h64 : g 64 = true) (h65 : g 65 = true) (h66 : g 66 = true) (h67 : g 67 = true)
    (h68 : g 68 = true) (h69 : g 69 = true) (h70 : g 70 = true) (h71 : g 71 = true)
    (h72 : g 72 = true) (h73 : g 73 = true) (h74 : g 74 = true) (h75 : g 75 = true)
    (h76 : g 76 = true) (h77 : g 77 = true) (h78 : g 78 = true)
    (b : Fin 79) : g b.val = true := by
  fin_cases b
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55
  · exact h56
  · exact h57
  · exact h58
  · exact h59
  · exact h60
  · exact h61
  · exact h62
  · exact h63
  · exact h64
  · exact h65
  · exact h66
  · exact h67
  · exact h68
  · exact h69
  · exact h70
  · exact h71
  · exact h72
  · exact h73
  · exact h74
  · exact h75
  · exact h76
  · exact h77
  · exact h78

private theorem allBlocks (b : Fin 79) : checkBlock (entry b.val) 128 = true :=
  choose79 (fun i => checkBlock (entry i) 128)
    intervalBlock0 intervalBlock1 intervalBlock2 intervalBlock3 intervalBlock4 intervalBlock5
    intervalBlock6 intervalBlock7 intervalBlock8 intervalBlock9 intervalBlock10 intervalBlock11
    intervalBlock12 intervalBlock13 intervalBlock14 intervalBlock15 intervalBlock16 intervalBlock17
    intervalBlock18 intervalBlock19 intervalBlock20 intervalBlock21 intervalBlock22 intervalBlock23
    intervalBlock24 intervalBlock25 intervalBlock26 intervalBlock27 intervalBlock28 intervalBlock29
    intervalBlock30 intervalBlock31 intervalBlock32 intervalBlock33 intervalBlock34 intervalBlock35
    intervalBlock36 intervalBlock37 intervalBlock38 intervalBlock39 intervalBlock40 intervalBlock41
    intervalBlock42 intervalBlock43 intervalBlock44 intervalBlock45 intervalBlock46 intervalBlock47
    intervalBlock48 intervalBlock49 intervalBlock50 intervalBlock51 intervalBlock52 intervalBlock53
    intervalBlock54 intervalBlock55 intervalBlock56 intervalBlock57 intervalBlock58 intervalBlock59
    intervalBlock60 intervalBlock61 intervalBlock62 intervalBlock63 intervalBlock64 intervalBlock65
    intervalBlock66 intervalBlock67 intervalBlock68 intervalBlock69 intervalBlock70 intervalBlock71
    intervalBlock72 intervalBlock73 intervalBlock74 intervalBlock75 intervalBlock76 intervalBlock77
    intervalBlock78 b

private lemma interval_prime (n : ℕ) (hn : 0 < n) (hnB : n < 10000) :
    ∃ p : ℕ, n.triangular < p ∧ p ≤ (n + 1).triangular ∧ p.Prime := by
  let b := (n - 1) / 128
  let j := (n - 1) % 128
  have hb : b < 79 := by dsimp only [b]; omega
  have hj : j < 128 := by dsimp only [j]; omega
  have hindex : 128 * b + j + 1 = n := by dsimp only [b, j]; omega
  have h := checkBlock_entry (entry b) 128 j hj (allBlocks ⟨b, hb⟩)
  simp only [entry, hindex, if_pos hnB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨n.triangular + offset b j, by omega, h.1.2.1, primeTest_sound h.1.2.2 h.2⟩

private lemma triangular_mono : Monotone Nat.triangular := by
  intro a b hab
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))

private lemma strict_of_lt {m n : ℕ} (hm : 0 < m) (hn : n ≤ 10000) (hlt : m < n) :
    OeisA262403.primeCountTriangular m < OeisA262403.primeCountTriangular n := by
  obtain ⟨p, hmp, hpn, hprime⟩ := interval_prime m hm (by omega)
  have hpn' : p ≤ n.triangular := hpn.trans (triangular_mono (by omega))
  have hlow := Nat.monotone_primeCounting' (show m.triangular + 1 ≤ p by omega)
  have hhigh : Nat.primeCounting' p < Nat.primeCounting' (n.triangular + 1) :=
    Nat.count_strict_mono hprime (by omega)
  exact hlow.trans_lt hhigh

end OMA.TriangularPrimeIntervals

open OMA.TriangularPrimeIntervals in
theorem OMA.solution : OMA.R_OeisA262403_conjecture_3_R1.H1 := by
  intro m n hm hmB hn hnB he
  rcases lt_trichotomy m n with h | h | h
  · exact ((strict_of_lt hm hnB h).ne he).elim
  · exact h
  · exact ((strict_of_lt hn hmB h).ne he.symm).elim
