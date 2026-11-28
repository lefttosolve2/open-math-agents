import OMAStatements.S_oeis_a223953
import Mathlib

-- Problem: A223953: Number of 6 X n 0..1 arrays with diagonals and antidiagonals unimodal and rows nondecreasing.
-- Upstream: formal-conjectures statements/oeis-a223953.lean:0 (declaration OMA.S_oeis_a223953.main)
-- Credit: @rgoldman73-dev

namespace A223953Proof

open OMA.S_oeis_a223953 PowerSeries

/-! ### Part 1: Compact 400-state DAG polynomial certificate -/

inductive BT (α : Type) where
  | leaf : α → BT α
  | node : BT α → BT α → BT α

def BT.get (t : BT α) (i : Nat) : Nat → α
  | 0 => match t with | BT.leaf a => a | BT.node l _ => l.get i 0
  | d + 1 => match t with
    | BT.leaf a => a
    | BT.node l r => if (i >>> d) &&& 1 == 0 then l.get i d else r.get i d

def nextU (st bit : Nat) : Option Nat :=
  if st == 0 then some (if bit == 1 then 1 else 0)
  else if st == 1 then some (if bit == 1 then 1 else 2)
  else if bit == 1 then none else some 2

def getBit (c k : Nat) : Nat := (c >>> k) &&& 1
def getAd (s k : Nat) : Nat := (s >>> (6 + 2 * k)) &&& 3
def getDg (s k : Nat) : Nat := (s >>> (16 + 2 * k)) &&& 3

def packRaw (c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 : Nat) : Nat :=
  c + 64 * (a0 + 4 * (a1 + 4 * (a2 + 4 * (a3 + 4 * (a4 + 4 * (d0 + 4 * (d1 + 4 * (d2 + 4 * (d3 + 4 * d4)))))))))

def initRaw (c : Nat) : Nat :=
  packRaw c (getBit c 1) (getBit c 2) (getBit c 3) (getBit c 4) (getBit c 5)
            (getBit c 0) (getBit c 1) (getBit c 2) (getBit c 3) (getBit c 4)

def stepRaw (s nc : Nat) : Option Nat :=
  let c := s &&& 63
  if (c &&& (63 - nc)) != 0 then none
  else match nextU (getAd s 0) (getBit nc 0) with
  | none => none
  | some _ =>
    match nextU (getAd s 1) (getBit nc 1), nextU (getAd s 2) (getBit nc 2),
          nextU (getAd s 3) (getBit nc 3), nextU (getAd s 4) (getBit nc 4),
          nextU (getDg s 4) (getBit nc 5),
          nextU (getDg s 0) (getBit nc 1), nextU (getDg s 1) (getBit nc 2),
          nextU (getDg s 2) (getBit nc 3), nextU (getDg s 3) (getBit nc 4) with
    | some a0, some a1, some a2, some a3, some _, some d1, some d2, some d3, some d4 =>
      some (packRaw nc a0 a1 a2 a3 (getBit nc 5) (getBit nc 0) d1 d2 d3 d4)
    | _, _, _, _, _, _, _, _, _ => none

def rawPacked : Nat := 0x55555fd54557e554557d5055bc954153d4056b8550557a9501474016ac150159c950153aa50043aa5aa85a95ab15a55ae55955bd54556f54956b95055ae5295ab14256ac5015ab12a5aa84296aa1025aa84016aa1001aa81401698a50051aa56a63aa5a886956967a95a18e55656fa55859e55456fa55059ea56063a95018ea96821aa58086a94021aa40006a46a6269569cda95a31295a98ca96a2169169c965567b5a558e5255a734a568c564567a56554f545567b52558e551553d54154f144567a50558e540563849169c9055a7342568c5045a7240568c5005a30291a988256a630a5a884246a62015a98c096a21011a988016a21001a881a91a915a45a6559159d54456754916995045a65291a914246a45011a914006a4250058ca51a59aa4686295195ba94616695115ba944166a91818aa44062a90010995597769561cc956967295a18da958312a5a085a51a536a4684595517715595bc95616769541cca56063654655da5185315515bc954167654455c55054f254051ca54063694414ca500436a540c4a960216a46044a940216a44044a90001a41a69194597669161c8946966291a18965547b45565dd2558735a550e5295831055a59c2568630a5a0859959b564566d59059b459151e914597649161c945547b52550e519593541561cd09583151151e941543950150e111593544164d104587240560c5005830265a6949169a5241a690146966091a188196925015a18c096821045a494106924011a188016821001a081a41a52594596d691619494694d291a11590596959151d514596d491619544547550151c51059694116195005861241a52414694d091a114106949011a114006842690689964163651058d9241a264106899001a225065aca4186925045aca41069290018465145d854656e2518599a450722918189941956690614854456e251059994115615015389401462910189a41052290010a65666b9a598a515517749541cc65646b055859c2560634a540c46964290a5808565145b454655d2518535a4506529181199519ae65064b9a518a669060919511ac154167095018d151157494414c65044b054051c2500431a510a42940214a440446904090a400065965ad94596b664666a96594b645666b92598a651652d94194b244666a90598a640662866546d45965ad26586959151b564146d05165ad14196b09161a5241869114517649141c864646a051859824606246544d505507342540c459652d11591ac4964290658494056063025808511513544144d104507240540c500503014594b450652c11191a841642910190a0116125041849004606200580840060206646655911995640665164145a4506559241852514516d4914194646455051853424604544145a50450654014184446455101914410614901181140060425945ad94516b664466a990192a59452d91519ae494629964143645064b924182651452d94114b244466a90518a6404628944143650050c910192a41060990018205945ad2650695991195164163499018514516b45045ac24506949041a46444655901194144163450058c244061490018419111a81441660910189141156490414864044a050051824004216514b445446b12510a4194125015018c0940214644455051053424404459050d114112c4904090640414050043024000451452d14114b044446a10510a440442804504941041240110188014021001008111111544044510410524044045001010144143450050c1101128410409100102011010504004100400420040004000000
def sidxPacked : Nat := 0xc1dc6d167b3596e56fb55a709649b4c6612fb85b6d7889bcd2657388b258ec65aa95a0a45b29d4c942813d2c93291399e4bb75b3173599e152a90289219c436523d90479c109224c66925244d252388c4146915984046111963fc158a5517a149e2b13b1cb6472890466bf0f613917eb88222cca3c9749a431d8831580bc81a20c8358121cc634c0d761341712a6bd0c71ab2b5016f98b0159a037b1f8dc7626ff569fb6f1955c336afd577ecf9b85eac3f9ba5faa3e5b25abed4df13d6c16715527bdd1ae58be56e10af9e3815099ae42966e15527ea2ff40b58c02b7e1f4ba2185ad156a080208c22c7b1d0ae0e7a9ccac0dbdd3df47b9db50b61fa83ecf8d52e0829cf43934caa0cbd535e6719d348a80bc3d31e4709cb44a60abcd8253168a44ac32b9146a314b86b0572b778a247a3a964923d1b8730d7aba782106e3177a0c6c305726d30b251a79002f15228f43e138ec3d258fc7188be5da18de390c0cc1285370e02e32041e04a1c3c8983a6d0b01cd815031ac2805bc5260aad4d25e9506582853948769f85a28761dc481b83ac5449d771fc5c29749a82604741a42403bbd19d475110668eeb3b08c3545739a02202bb511cc6708006eb43729981e00
def rankPacked : Nat := 0x82c0e08fdb0b96057c4dbeebd85c7cfe2f0980be5d6df5ba8d263f0d82c0ae2bc6271d7fc458efd62bee1f0d8dc662f15849bcf91a9298c462cd76f43610f37c401f8ef75391a2af5b2a5449a440e47c340a868200a024ee29077fbd9d0db59a7d2f53bde0ec17aafde70581c049e6c7f464f523349d498c07e9aa2e4b332f9f6485e3e22a64899e242728f9c23aef23981ed0f1063b5a2add158e07b2b8fc6e18c3683c9eecb572d5dce971afd76a850a6506773989c662f0a064461f07824072e87c4da8da85c19e2f57f3e9dae770b3958b2532792d71b2d669f45a0d5eed55badd2445d3d4bd0d2196970f3202d9e10b2c425bee6c66a9b054376e1bc790e62b4e24d9b75b6e570358a46cc4691a85035370edb06d1d5a6bb6cb4536a35cab52a8f4395199051e8d168a876393099e69130c994ad5a194964e1704c30be5d29d40982c94c9045210883c0e0400a531d8cc2982cd783d192ab58bb1cce05eae54a9d4ad9eb76bb559a9950b252e9d5aaa5268d42ac54a9144a0191032831200b0523a9c639182b140e8703409462c06619c4830319289a2d0905d90aa58184924c160442c572891c8841108741a0700af170a44e250aa4f2310c80200e0300c00
def initPacked : Nat := 0xc7e3aad557f3e5f0f75a208e8733e1c8e2708faf83017130582a14510b8261211844200fc6e25b6da2f968b258500b01c0d10030160a8e2ec12080e81c0c054e8a408030d0080200
def isInitMask : Nat := 0xe20000000000006000000000000090000000438000000c0000004810000520000004101f0000870000000000524925ffffff
def slMask : Nat := 0xfff0003800200000000003008000000000000000000000000840000000000000000000000000000000000000000000000001
def qPacked : Nat := 0x801fc7ea2789d08c71fc60a3980600801fc80e2768a26919b286601802007f20389da289a466ca19806007fe01812017ae17809ef82200801ff80604805eb85e027be08802007f60a7f1ea875fe7ca068020080200801fc83df977e3a76609806007f60a7f1ea875fe7ca0680200801fd835ee80a117c6048020080200801ff80dff7ea0581df581200802007fe037fdfa816077d604802007f60d7ba02845f18120080200805fa83dec83dfa8060080200802047b2247b1ec891ec8120080200819e984a276c227849e981a00802047ddf38cddf7b609885e182200811f77ce3377ded8262178608802067a61289db089e127a60680200819e984a276c227849e981a00802047b2247b1ec891ec8120080200811ec891ec7b2247b20480200802047b2247b1ec891ec8120080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200801ff815f6829fb806008020080200801fe825f380a0c7d60380200802007fa097ce02831f580e00802047b2247b1ec891ec8120080200805fa83dec83dfa8060080200802067a61289db089e127a60680200811ec891ec7b2247b20480200802047ddf38cddf7b609885e182200819e984a276c227849e981a00802047ddf38cddf7b609885e182200819e984a276c227849e981a00802047b2247b1ec891ec8120080200811ec891ec7b2247b20480200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200801ff815f6829fb806008020080200805fa83dec83dfa80600802008021b59f5f1aee1795e58260080200819dc96988969dc81a0080200802067725a6225a772068020080200805fa83dec83dfa8060080200802037c61b7c5f186df180e0080200831dc792fc173346b1f482200802037e5eb9a551a4dc182e0080200831c49b1c47126c7120c80200802037c61b7c5f186df180e008020080df581e1577607855ef81200802017fdf981e236965b7560880200819ea83a2a6ea0e8a9de82200802037d607855dd81e157be0480200805ff7e20e839c88e1ea80601802017fdf883a0e722387aa018060080df581e1577607855ef81200802037d607855dd81e157be048020080df581e1577607855ef81200802037c61b7c5f186df180e0080200819e28d9e278a3678a0680200802037c61b7c5f186df180e008020080df186df17c61b7c60380200802037c61b7c5f186df180e008020080df186df17c61b7c60380200802017ea0f7b20f7ea018020080200811e88f1b08f1e88120080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802037c61b7c5f186df180e008020080df581e1577607855ef81200802037d607855dd81e157be048020080df186df17c61b7c60380200802037c61b7c5f186df180e0080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802007fe057da0a7ee018020080200802007fa0b7a6167e1ff80600802037c61b7c5f186df180e0080200805fa83dec83dfa8060080200802037d607855dd81e157be048020080df186df17c61b7c60380200802037d607855dd81e157be048020080df186df17c61b7c60380200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802007fe057da0a7ee018020080200831dc792fc173346b1f4822008020c7126c711c49b1c4832008020080df97ae69546937060b80200802037c61b7c5f186df180e0080200811e88f1b08f1e88120080200802017ea0f7b20f7ea01802008020080df186df17c61b7c60380200802017ea0f7b20f7ea018020080200819ea83a2a6ea0e8a9de82200802017fdf981e236965b756088020080df581e1577607855ef812008020678a36789e28d9e281a008020080df186df17c61b7c60380200802037d607855dd81e157be048020080df186df17c61b7c60380200802017fdf883a0e722387aa018060080df581e1577607855ef81200802037d607855dd81e157be0480200805ff7e20e839c88e1ea80601802037d607855dd81e157be048020080df186df17c61b7c60380200802037c61b7c5f186df180e008020080df186df17c61b7c60380200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa806008020080200805fa83dec83dfa80600802008020c6f29c532647d1f48120080200811e88f1b08f1e88120080200802047a23c6c23c7a2048020080200805fa83dec83dfa80600802008020c70284622148c1dc8220080200831c0a11888523077208802008020c6f29c532647d1f48120080200815e292d9c92de28160080200802047a23c6c23c7a2048020080200815e292d9c92de28160080200802047a23c6c23c7a2048020080200805fa83dec83dfa8060080200802027da127d9f6849f680a0080200809f6849f67da127da0280200802027da127d9f6849f680a0080200805fe7de286fe367a60480200802047b2247b1ec891ec8120080200809f6849f67da127da0280200802027edf58eda1925e78060180200805fe7de286fe367a60480200802027da127d9f6849f680a0080200811ec891ec7b2247b20480200802027da127d9f6849f680a0080200805fd7fa1378a137f9fd80600802017f5fe84de284dfe7f60180200805fd7fa1378a137f9fd80600802027da127d9f6849f680a0080200809f6849f67da127da0280200802027da127d9f6849f680a0080200809f6849f67da127da0280200802027da127d9f6849f680a0080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200831bca714c991f47d20480200802047a23c6c23c7a2048020080200811e88f1b08f1e88120080200802017ea0f7b20f7ea018020080200809f6849f67da127da0280200802017f9f78a1bf8d9e98120080200811ec891ec7b2247b20480200802027da127d9f6849f680a0080200805fd7fa1378a137f9fd80600802017f5fe84de284dfe7f60180200809f6849f67da127da0280200802027da127d9f6849f680a0080200809f6849f67da127da0280200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f5861e782a037f20180200802027d61879e0a80dfc8060080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200801ff815f6829fb8060080200802027d61879e0a80dfc8060080200805fa83dec83dfa8060080200802027d61879e0a80dfc8060080200805fa83dec83dfa8060080200802007fe057da0a7ee018020080200811ec891ec7b2247b20480200802017f9f78a1bf8d9e98120080200809f6849f67da127da0280200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802027da127d9f6849f680a0080200805fa83dec83dfa8060080200802017f5fe84de284dfe7f60180200809f6849f67da127da0280200802027da127d9f6849f680a0080200805fd7fa1378a137f9fd80600802027da127d9f6849f680a0080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802027da127d9f6849f680a0080200805fa83dec83dfa8060080200802027edf58eda1925e78060180200811ec891ec7b2247b20480200802027da127d9f6849f680a0080200805fe7de286fe367a60480200802027da127d9f6849f680a0080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802047b2247b1ec891ec8120080200805fe7de286fe367a60480200802027da127d9f6849f680a0080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200809f6849f67da127da0280200802027da127d9f6849f680a0080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f6849f67da127da0280200802017f5fe84de284dfe7f60180200809f6849f67da127da0280200802017f5fe84de284dfe7f60180200809f6849f67da127da0280200802027da127d9f6849f680a0080200805fd7fa1378a137f9fd80600802027da127d9f6849f680a0080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa806008020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea01802008020080def89dd3865fd7f60180200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802027d21e7621e7d202802008020080def89dd3865fd7f60180200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200805fb825fb7ee097ee0180200802017ee097edfb825fb8060080200805fb825fb7ee097ee0180200802017ee097edfb825fb8060080200805fb825fb7ee097ee0180200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802037be2774e197f5fd8060080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200805fb825fb7ee097ee0180200802017ee097edfb825fb8060080200805fb825fb7ee097ee0180200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802027d21e7621e7d2028020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200809f4879d8879f480a0080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fb825fb7ee097ee0180200802017ea0f7b20f7ea018020080200805fb825fb7ee097ee0180200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ee097edfb825fb8060080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fb825fb7ee097ee0180200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ee097edfb825fb8060080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fb825fb7ee097ee0180200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ee097edfb825fb8060080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fb825fb7ee097ee0180200802017ea0f7b20f7ea018020080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea018020080200805fa83dec83dfa8060080200802017ea0f7b20f7ea01
def predsBT : BT (List Nat) := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [0])) (BT.node (BT.leaf [0]) (BT.leaf [0]))) (BT.node (BT.node (BT.leaf [0]) (BT.leaf [0])) (BT.node (BT.leaf [0]) (BT.leaf [0])))) (BT.node (BT.node (BT.node (BT.leaf [0]) (BT.leaf [0])) (BT.node (BT.leaf [0]) (BT.leaf [0]))) (BT.node (BT.node (BT.leaf [0]) (BT.leaf [0])) (BT.node (BT.leaf [0]) (BT.leaf [0]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [0]) (BT.leaf [0])) (BT.node (BT.leaf [0]) (BT.leaf [0]))) (BT.node (BT.node (BT.leaf [0]) (BT.leaf [0])) (BT.node (BT.leaf [0]) (BT.leaf [0])))) (BT.node (BT.node (BT.node (BT.leaf [0]) (BT.leaf [1])) (BT.node (BT.leaf [0,1]) (BT.leaf [1]))) (BT.node (BT.node (BT.leaf [1]) (BT.leaf [0,1])) (BT.node (BT.leaf [1]) (BT.leaf [1])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [0,1]) (BT.leaf [1])) (BT.node (BT.leaf [1]) (BT.leaf [0,1]))) (BT.node (BT.node (BT.leaf [1]) (BT.leaf [1])) (BT.node (BT.leaf [0,1]) (BT.leaf [1])))) (BT.node (BT.node (BT.node (BT.leaf [2]) (BT.leaf [0,2])) (BT.node (BT.leaf [2]) (BT.leaf [2]))) (BT.node (BT.node (BT.leaf [0,2]) (BT.leaf [2])) (BT.node (BT.leaf [0,2]) (BT.leaf [2]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [3]) (BT.leaf [3])) (BT.node (BT.leaf [3]) (BT.leaf [3]))) (BT.node (BT.node (BT.leaf [3]) (BT.leaf [3])) (BT.node (BT.leaf [3]) (BT.leaf [3])))) (BT.node (BT.node (BT.node (BT.leaf [3]) (BT.leaf [3])) (BT.node (BT.leaf [4]) (BT.leaf [4]))) (BT.node (BT.node (BT.leaf [4]) (BT.leaf [4])) (BT.node (BT.leaf [4]) (BT.leaf [5]))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [5]) (BT.leaf [5])) (BT.node (BT.leaf [5]) (BT.leaf [5]))) (BT.node (BT.node (BT.leaf [5]) (BT.leaf [5])) (BT.node (BT.leaf [5]) (BT.leaf [5])))) (BT.node (BT.node (BT.node (BT.leaf [5]) (BT.leaf [6])) (BT.node (BT.leaf [5,6]) (BT.leaf [6]))) (BT.node (BT.node (BT.leaf [6]) (BT.leaf [5,6])) (BT.node (BT.leaf [6]) (BT.leaf [7]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [7]) (BT.leaf [8])) (BT.node (BT.leaf [9]) (BT.leaf [10]))) (BT.node (BT.node (BT.leaf [10]) (BT.leaf [10])) (BT.node (BT.leaf [10]) (BT.leaf [10])))) (BT.node (BT.node (BT.node (BT.leaf [0,10]) (BT.leaf [0,10])) (BT.node (BT.leaf [0,10]) (BT.leaf [11]))) (BT.node (BT.node (BT.leaf [10,11]) (BT.leaf [11])) (BT.node (BT.leaf [1,11]) (BT.leaf [0,1,10,11])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [12]) (BT.leaf [10,12])) (BT.node (BT.leaf [2,12]) (BT.leaf [13]))) (BT.node (BT.node (BT.leaf [13]) (BT.leaf [14])) (BT.node (BT.leaf [15]) (BT.leaf [15])))) (BT.node (BT.node (BT.node (BT.leaf [15]) (BT.leaf [15])) (BT.node (BT.leaf [15]) (BT.leaf [15]))) (BT.node (BT.node (BT.leaf [15]) (BT.leaf [15])) (BT.node (BT.leaf [15]) (BT.leaf [15]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [0,15]) (BT.leaf [0,15])) (BT.node (BT.leaf [0,15]) (BT.leaf [0,15]))) (BT.node (BT.node (BT.leaf [0,15]) (BT.leaf [16])) (BT.node (BT.leaf [15,16]) (BT.leaf [16])))) (BT.node (BT.node (BT.node (BT.leaf [16]) (BT.leaf [15,16])) (BT.node (BT.leaf [16]) (BT.leaf [1,16]))) (BT.node (BT.node (BT.leaf [0,1,15,16]) (BT.leaf [1,16])) (BT.node (BT.leaf [17]) (BT.leaf [15,17])))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [17]) (BT.leaf [2,17])) (BT.node (BT.leaf [0,2,15,17]) (BT.leaf [18]))) (BT.node (BT.node (BT.leaf [18]) (BT.leaf [18])) (BT.node (BT.leaf [18]) (BT.leaf [3,18])))) (BT.node (BT.node (BT.node (BT.leaf [3,18]) (BT.leaf [19])) (BT.node (BT.leaf [19]) (BT.leaf [4,19]))) (BT.node (BT.node (BT.leaf [20]) (BT.leaf [20])) (BT.node (BT.leaf [20]) (BT.leaf [20]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [20]) (BT.leaf [21])) (BT.node (BT.leaf [20,21]) (BT.leaf [21]))) (BT.node (BT.node (BT.leaf [22]) (BT.leaf [23])) (BT.node (BT.leaf [24]) (BT.leaf [25])))) (BT.node (BT.node (BT.node (BT.leaf [25]) (BT.leaf [25])) (BT.node (BT.leaf [25]) (BT.leaf [25]))) (BT.node (BT.node (BT.leaf [2,25,26]) (BT.leaf [0,1,2,26])) (BT.node (BT.leaf [2,25,26]) (BT.leaf [2,25,26])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [0,1,2,26]) (BT.leaf [2,25,26])) (BT.node (BT.leaf [0,1,2,26]) (BT.leaf [2,25,26]))) (BT.node (BT.node (BT.leaf [28]) (BT.leaf [28])) (BT.node (BT.leaf [7,28,29]) (BT.leaf [7,28,29])))) (BT.node (BT.node (BT.node (BT.leaf [31]) (BT.leaf [25,31])) (BT.node (BT.leaf [12,31,32]) (BT.leaf [10,11,12,32]))) (BT.node (BT.node (BT.leaf [2,12,25,26,31,32]) (BT.leaf [34])) (BT.node (BT.leaf [34]) (BT.leaf [25,34]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [17,34,35]) (BT.leaf [15,16,17,35])) (BT.node (BT.leaf [17,34,35]) (BT.leaf [2,17,25,26,34,35]))) (BT.node (BT.node (BT.leaf [0,1,2,15,16,17,26,35]) (BT.leaf [37])) (BT.node (BT.leaf [22,37,38]) (BT.leaf [40])))) (BT.node (BT.node (BT.node (BT.leaf [40]) (BT.leaf [40])) (BT.node (BT.leaf [3,40,41]) (BT.leaf [0,2,3,41]))) (BT.node (BT.node (BT.leaf [3,40,41]) (BT.leaf [3,40,41])) (BT.node (BT.leaf [0,2,3,41]) (BT.leaf [43]))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [13,43,44]) (BT.leaf [45])) (BT.node (BT.leaf [40,45]) (BT.leaf [18,45,46]))) (BT.node (BT.node (BT.leaf [15,17,18,46]) (BT.leaf [3,18,40,41,45,46])) (BT.node (BT.leaf [48]) (BT.leaf [48])))) (BT.node (BT.node (BT.node (BT.leaf [8,48,50]) (BT.leaf [54])) (BT.node (BT.leaf [23,54,56]) (BT.leaf [63]))) (BT.node (BT.node (BT.leaf [63]) (BT.leaf [64])) (BT.node (BT.leaf [8,63,66]) (BT.leaf [9,64,67]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [73]) (BT.leaf [83])) (BT.node (BT.leaf [83]) (BT.leaf [83]))) (BT.node (BT.node (BT.leaf [84]) (BT.leaf [83,84])) (BT.node (BT.leaf [85]) (BT.leaf [5,83,88])))) (BT.node (BT.node (BT.node (BT.leaf [5,83,88]) (BT.leaf [5,83,88])) (BT.node (BT.leaf [0,5,10,88]) (BT.leaf [0,5,10,88]))) (BT.node (BT.node (BT.leaf [6,84,89]) (BT.leaf [5,6,83,84,88,89])) (BT.node (BT.leaf [1,6,11,89]) (BT.leaf [7,85,90])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [91]) (BT.leaf [85,91,92])) (BT.node (BT.leaf [28,91,94]) (BT.leaf [7,28,29,85,90,91,92,94,95]))) (BT.node (BT.node (BT.leaf [96]) (BT.leaf [102])) (BT.node (BT.leaf [102]) (BT.leaf [102])))) (BT.node (BT.node (BT.node (BT.leaf [102]) (BT.leaf [102])) (BT.node (BT.leaf [103]) (BT.leaf [102,103]))) (BT.node (BT.node (BT.leaf [103]) (BT.leaf [104])) (BT.node (BT.leaf [102,104]) (BT.leaf [105]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [105]) (BT.leaf [106])) (BT.node (BT.leaf [10,102,112]) (BT.leaf [10,102,112]))) (BT.node (BT.node (BT.leaf [10,102,112]) (BT.leaf [10,102,112])) (BT.node (BT.leaf [10,102,112]) (BT.leaf [0,10,15,112])))) (BT.node (BT.node (BT.node (BT.leaf [0,10,15,112]) (BT.leaf [0,10,15,112])) (BT.node (BT.leaf [11,103,113]) (BT.leaf [10,11,102,103,112,113]))) (BT.node (BT.node (BT.leaf [11,103,113]) (BT.leaf [1,11,16,113])) (BT.node (BT.leaf [0,1,10,11,15,16,112,113]) (BT.leaf [12,104,114]))))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [10,12,102,104,112,114]) (BT.leaf [2,12,17,114])) (BT.node (BT.leaf [13,105,115]) (BT.leaf [13,105,115]))) (BT.node (BT.node (BT.leaf [14,106,116]) (BT.leaf [117])) (BT.node (BT.leaf [104,117,118]) (BT.leaf [102,103,104,118])))) (BT.node (BT.node (BT.node (BT.leaf [31,117,123]) (BT.leaf [25,31,34,123])) (BT.node (BT.leaf [12,31,32,104,114,117,118,123,124]) (BT.leaf [10,11,12,32,102,103,104,112,113,114,118,124]))) (BT.node (BT.node (BT.leaf [2,12,17,25,26,31,32,34,35,114,123,124]) (BT.leaf [126])) (BT.node (BT.leaf [105,126,127]) (BT.leaf [43,126,129]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [13,43,44,105,115,126,127,129,130]) (BT.leaf [131])) (BT.node (BT.leaf [151]) (BT.leaf [151]))) (BT.node (BT.node (BT.leaf [151]) (BT.leaf [153])) (BT.node (BT.leaf [154]) (BT.leaf [151,154])))) (BT.node (BT.node (BT.node (BT.leaf [40,151,156]) (BT.leaf [40,151,156])) (BT.node (BT.leaf [40,151,156]) (BT.leaf [3,4,40,41,156,157]))) (BT.node (BT.node (BT.leaf [0,1,2,3,4,26,41,157]) (BT.leaf [3,4,40,41,156,157])) (BT.node (BT.leaf [3,4,40,41,156,157]) (BT.leaf [0,1,2,3,4,26,41,157])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [43,153,159]) (BT.leaf [13,14,43,44,159,160])) (BT.node (BT.leaf [45,154,161]) (BT.leaf [40,45,151,154,156,161]))) (BT.node (BT.node (BT.leaf [18,19,45,46,161,162]) (BT.leaf [15,16,17,18,19,35,46,162])) (BT.node (BT.leaf [3,4,18,19,40,41,45,46,156,157,161,162]) (BT.leaf [168])))) (BT.node (BT.node (BT.node (BT.leaf [96,168,170]) (BT.leaf [173])) (BT.node (BT.leaf [153,173,175]) (BT.leaf [126,173,176]))) (BT.node (BT.node (BT.leaf [105,106,126,127,176,177]) (BT.leaf [43,126,129,153,159,173,175,176,179])) (BT.node (BT.leaf [13,14,43,44,105,106,115,116,126,127,129,130,159,160,176,177,179,180]) (BT.leaf [183]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [183]) (BT.leaf [185])) (BT.node (BT.leaf [48,183,186]) (BT.leaf [5,7,8,48,50,186,187]))) (BT.node (BT.node (BT.leaf [54,185,189]) (BT.leaf [20,22,23,54,56,189,190])) (BT.node (BT.leaf [193]) (BT.leaf [131,193,195])))) (BT.node (BT.node (BT.node (BT.leaf [8,48,50,63,66,198,203]) (BT.leaf [209])) (BT.node (BT.leaf [209]) (BT.leaf [210]))) (BT.node (BT.node (BT.leaf [212]) (BT.leaf [63,209,215])) (BT.node (BT.leaf [64,210,216]) (BT.leaf [3,8,13,63,66,215,218]))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [4,9,14,64,67,216,219]) (BT.leaf [73,212,220])) (BT.node (BT.leaf [224]) (BT.leaf [229]))) (BT.node (BT.node (BT.leaf [229]) (BT.leaf [229])) (BT.node (BT.leaf [230]) (BT.leaf [229,230])))) (BT.node (BT.node (BT.node (BT.leaf [231]) (BT.leaf [234])) (BT.node (BT.leaf [231,234,235]) (BT.leaf [237]))) (BT.node (BT.node (BT.leaf [83,229,242]) (BT.leaf [83,229,242])) (BT.node (BT.leaf [83,229,242]) (BT.leaf [84,230,243]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [83,84,229,230,242,243]) (BT.leaf [85,231,244])) (BT.node (BT.leaf [5,20,83,88,242,247]) (BT.leaf [5,20,83,88,242,247]))) (BT.node (BT.node (BT.leaf [5,20,83,88,242,247]) (BT.leaf [0,5,10,15,20,88,112,247])) (BT.node (BT.leaf [0,5,10,15,20,88,112,247]) (BT.leaf [6,21,84,89,243,248])))) (BT.node (BT.node (BT.node (BT.leaf [5,6,20,21,83,84,88,89,242,243,247,248]) (BT.leaf [1,6,11,16,21,89,113,248])) (BT.node (BT.leaf [7,22,85,90,244,249]) (BT.leaf [91,234,250]))) (BT.node (BT.node (BT.leaf [85,91,92,231,234,235,244,250,251]) (BT.leaf [28,37,91,94,250,253])) (BT.node (BT.leaf [7,22,28,29,37,38,85,90,91,92,94,95,244,249,250,251,253,254]) (BT.leaf [96,237,255])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [261]) (BT.leaf [237,261,262])) (BT.node (BT.leaf [168,261,264]) (BT.leaf [96,168,170,237,255,261,262,264,266]))) (BT.node (BT.node (BT.leaf [269]) (BT.leaf [274])) (BT.node (BT.leaf [274]) (BT.leaf [276])))) (BT.node (BT.node (BT.node (BT.leaf [278]) (BT.leaf [183,274,280])) (BT.node (BT.leaf [185,276,282]) (BT.leaf [183,186,280,283]))) (BT.node (BT.node (BT.leaf [5,6,7,8,9,29,186,187,283,284]) (BT.leaf [185,189,282,286])) (BT.node (BT.leaf [20,21,22,23,24,38,189,190,286,287]) (BT.leaf [193,278,290]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf [193,195,290,292]) (BT.leaf [297])) (BT.node (BT.leaf [269,297,299]) (BT.leaf [48,183,186,198,303]))) (BT.node (BT.node (BT.leaf [63,203,209,215,313]) (BT.leaf [323])) (BT.node (BT.leaf [323]) (BT.leaf [324])))) (BT.node (BT.node (BT.node (BT.leaf [326]) (BT.leaf [329])) (BT.node (BT.leaf [209,323,332]) (BT.leaf [210,324,333]))) (BT.node (BT.node (BT.leaf [212,326,335]) (BT.leaf [209,215,332,338])) (BT.node (BT.leaf [210,216,333,339]) (BT.leaf [3,8,13,18,23,115,215,218,338,341])))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf [4,9,14,19,24,116,216,219,339,342]) (BT.leaf [212,220,335,343])) (BT.node (BT.leaf [224,329,347]) (BT.leaf [352]))) (BT.node (BT.node (BT.leaf [183,274,280,303,357]) (BT.leaf [5,7,8,48,50,66,186,187,198,312,371])) (BT.node (BT.leaf [3,8,13,50,63,66,203,215,218,312,372]) (BT.leaf [209,313,323,332,373])))) (BT.node (BT.node (BT.node (BT.leaf [183,186,280,283,303,371,388]) (BT.leaf [0,2,3,5,7,8,10,12,13,41,44,50,66,88,90,187,218,312,389,390])) (BT.node (BT.leaf [209,215,313,332,338,372,391]) (BT.leaf [5,6,7,8,9,29,66,67,186,187,283,284,371,389,392]))) (BT.node (BT.node (BT.leaf [3,8,13,18,23,50,56,115,215,218,338,341,372,390,394]) (BT.leaf [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,26,29,32,41,44,66,67,88,89,90,95,157,160,187,218,219,284,389,393,395])) (BT.node (BT.leaf [0,2,3,5,7,8,10,12,13,15,17,18,20,22,23,41,44,46,50,56,88,90,112,114,115,130,187,190,218,247,249,341,390,393,396]) (BT.leaf [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,29,32,35,38,41,44,46,88,89,90,95,112,113,114,115,116,124,130,157,160,162,180,187,190,218,219,247,248,249,254,284,287,341,342,393,397,398]))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))) (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))) (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))) (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))) (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))) (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))) (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))) (BT.node (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf []))) (BT.node (BT.node (BT.leaf []) (BT.leaf [])) (BT.node (BT.leaf []) (BT.leaf [])))))))))

def rawAt (i : Nat) : Nat := (rawPacked >>> (i * 26)) &&& 67108863
def sidxAt (i : Nat) : Nat := (sidxPacked >>> (i * 9)) &&& 511
def rankAt (i : Nat) : Nat := (rankPacked >>> (i * 9)) &&& 511
def initAt (c : Nat) : Nat := (initPacked >>> (c * 9)) &&& 511
def isInitAt (i : Nat) : Bool := ((isInitMask >>> i) &&& 1) == 1
def slAt (i : Nat) : Bool := ((slMask >>> i) &&& 1) == 1
def predsAt (i : Nat) : List Nat := predsBT.get i 9
def qRaw (v k : Nat) : Nat := if k < 11 then (qPacked >>> (v * 110 + k * 10)) &&& 1023 else 512
def qShiftRaw (v k : Nat) : Nat := if k == 0 then 512 else qRaw v (k - 1)

def binom7Off : Nat → Nat
  | 0 => 65 | 1 => 57 | 2 => 85 | 3 => 29 | 4 => 99 | 5 => 43 | 6 => 71 | 7 => 63 | _ => 64

def targetOff : Nat → Nat
  | 0 => 204864 | 1 => 205081 | 2 => 203065 | 3 => 207346 | 4 => 204465 | 5 => 202938
  | 6 => 205587 | 7 => 205567 | 8 => 204374 | 9 => 204652 | 10 => 204893 | _ => 0

def bsearchGo (target : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if hi ≤ lo then none
    else
      let mid := (lo + hi) / 2
      let idx := sidxAt mid
      let v := rawAt idx
      if v == target then some idx
      else if v < target then bsearchGo target fuel (mid + 1) hi
      else bsearchGo target fuel lo mid

def findIdx (r : Nat) : Option Nat := bsearchGo r 10 0 400

def listStrictIncBelow (bound : Nat) : List Nat → Bool
  | [] => true
  | [x] => x < bound
  | x :: y :: rest => x < y && listStrictIncBelow bound (y :: rest)

def memSorted (x : Nat) : List Nat → Bool
  | [] => false
  | y :: rest => if x == y then true else if x < y then false else memSorted x rest

def allRange (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, hi => hi ≤ lo
  | d + 1, lo, hi =>
    if hi ≤ lo then true
    else if lo + 1 == hi then p lo
    else let mid := (lo + hi) / 2; allRange p d lo mid && allRange p d mid hi

def sumRange (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, hi => if lo + 1 == hi then f lo else 0
  | d + 1, lo, hi =>
    if hi ≤ lo then 0
    else if lo + 1 == hi then f lo
    else let mid := (lo + hi) / 2; sumRange f d lo mid + sumRange f d mid hi

def sumPreds (k : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => qShiftRaw u k + sumPreds k us

def checkSorted : Bool :=
  allRange (fun i => let r := rankAt i; r < 400 && sidxAt r == i) 10 0 400 &&
  allRange (fun k => rawAt (sidxAt k) < rawAt (sidxAt (k + 1))) 10 0 399

def checkInits : Bool :=
  allRange (fun c => let v := initAt c; v < 400 && rawAt v == initRaw c && isInitAt v) 8 0 64 &&
  allRange (fun v => if isInitAt v then let c := rawAt v &&& 63; c < 64 && initAt c == v else true) 10 0 400

def checkFwd : Bool :=
  allRange (fun u =>
    let su := rawAt u
    allRange (fun nc =>
      match stepRaw su nc with
      | none => true
      | some r =>
        match findIdx r with
        | none => false
        | some v => v < 400 && rawAt v == r &&
          if u == v then slAt v
          else u < v && memSorted u (predsAt v)) 8 0 64) 10 0 400

def checkBwd : Bool :=
  allRange (fun v =>
    let sv := rawAt v
    let cv := sv &&& 63
    let ps := predsAt v
    listStrictIncBelow v ps &&
    (if slAt v then stepRaw sv cv == some sv else true) &&
    ps.all (fun u => stepRaw (rawAt u) cv == some sv)) 10 0 400

def checkQ : Bool :=
  allRange (fun v =>
    let ps := predsAt v
    let sl := slAt v
    let ini := isInitAt v
    allRange (fun k =>
      qRaw v k + 512 * ps.length + 64 ==
      (if sl then qShiftRaw v k else 512) + (if ini then binom7Off k else 64) + sumPreds k ps) 5 0 12) 10 0 400 &&
  allRange (fun k => sumRange (fun v => qRaw v k) 10 0 400 == targetOff k) 5 0 11

theorem hSorted : checkSorted = true := by decide +kernel
theorem hInits : checkInits = true := by decide +kernel
theorem hFwd : checkFwd = true := by decide +kernel
theorem hBwd : checkBwd = true := by decide +kernel
theorem hQ : checkQ = true := by decide +kernel

/-! ### Part 2: Soundness of range / list checkers -/

lemma allRange_spec (p : Nat → Bool) :
    ∀ d lo hi, allRange p d lo hi = true → ∀ i, lo ≤ i → i < hi → p i = true
  | 0, lo, hi, h, i, hlo, hhi => by
    simp [allRange] at h; omega
  | d + 1, lo, hi, h, i, hlo, hhi => by
    unfold allRange at h
    split_ifs at h with h1 h2
    · omega
    · simp only [beq_iff_eq] at h2
      have : i = lo := by omega
      subst this; exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hi_mid : i < (lo + hi) / 2
      · exact allRange_spec p d lo ((lo + hi) / 2) h.1 i hlo hi_mid
      · exact allRange_spec p d ((lo + hi) / 2) hi h.2 i (by omega) hhi

lemma sumRange_eq_Ico (f : Nat → Nat) :
    ∀ d lo hi, hi - lo ≤ 2 ^ d → sumRange f d lo hi = ∑ i ∈ Finset.Ico lo hi, f i
  | 0, lo, hi, hle => by
    simp only [pow_zero] at hle
    unfold sumRange
    split_ifs with h1
    · simp only [beq_iff_eq] at h1
      subst h1; simp [Nat.Ico_succ_singleton]
    · simp only [beq_iff_eq] at h1
      have hle' : hi ≤ lo := by omega
      simp [Finset.Ico_eq_empty_of_le hle']
  | d + 1, lo, hi, hle => by
    unfold sumRange
    split_ifs with h1 h2
    · simp [Finset.Ico_eq_empty_of_le h1]
    · simp only [beq_iff_eq] at h2
      subst h2; simp [Nat.Ico_succ_singleton]
    · simp only [beq_iff_eq] at h2
      dsimp only
      have hmid1 : lo ≤ (lo + hi) / 2 := by omega
      have hmid2 : (lo + hi) / 2 ≤ hi := by omega
      have hsz1 : (lo + hi) / 2 - lo ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      have hsz2 : hi - (lo + hi) / 2 ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [sumRange_eq_Ico f d lo ((lo + hi) / 2) hsz1,
          sumRange_eq_Ico f d ((lo + hi) / 2) hi hsz2,
          Finset.sum_Ico_consecutive f hmid1 hmid2]

lemma listStrictIncBelow_spec (b : Nat) :
    ∀ l, listStrictIncBelow b l = true → l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < b
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [x], h => by
    simp only [listStrictIncBelow, decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _, by simpa⟩
  | x :: y :: rest, h => by
    simp only [listStrictIncBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hp, hlt⟩ := listStrictIncBelow_spec b (y :: rest) h.2
    refine ⟨List.Pairwise.cons ?_ hp, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp hp).1 z hz')
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact lt_trans h.1 (hlt y (by simp))
      · exact hlt z hz'

lemma memSorted_mem (x : Nat) : ∀ l, memSorted x l = true → x ∈ l
  | [], h => by simp [memSorted] at h
  | y :: rest, h => by
    unfold memSorted at h
    by_cases h1 : x = y
    · exact List.mem_cons.mpr (Or.inl h1)
    · have hne : (x == y) = false := beq_false_of_ne h1
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : x < y
      · simp [h2] at h
      · simp only [h2, ↓reduceIte] at h
        exact List.mem_cons.mpr (Or.inr (memSorted_mem x rest h))

lemma sumPreds_eq_sum (k : Nat) :
    ∀ l : List Nat, l.Nodup → sumPreds k l = ∑ u ∈ l.toFinset, qShiftRaw u k
  | [], _ => by simp [sumPreds]
  | u :: us, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [sumPreds, List.toFinset_cons]
    rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), sumPreds_eq_sum k us hnd.2]

/-! ### Part 3: Graph & packing lemmas extracted from the certificate -/

lemma rawAt_sidxAt_strictMono : ∀ {k1 k2}, k1 < k2 → k2 < 400 → rawAt (sidxAt k1) < rawAt (sidxAt k2) := by
  have hstep : ∀ k < 399, rawAt (sidxAt k) < rawAt (sidxAt (k + 1)) := by
    have h := (Bool.and_eq_true _ _).mp hSorted
    intro k hk
    have := allRange_spec _ 10 0 399 h.2 k (Nat.zero_le _) hk
    simpa using this
  intro k1 k2 hlt hk2
  induction k2 with
  | zero => omega
  | succ m ih =>
    by_cases h : k1 = m
    · subst h; exact hstep k1 (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (hstep m (by omega))

lemma rawAt_injective {i j : Nat} (hi : i < 400) (hj : j < 400) (heq : rawAt i = rawAt j) : i = j := by
  have h := (Bool.and_eq_true _ _).mp hSorted
  have hri := allRange_spec _ 10 0 400 h.1 i (Nat.zero_le _) hi
  have hrj := allRange_spec _ 10 0 400 h.1 j (Nat.zero_le _) hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hri hrj
  have hreq : rankAt i = rankAt j := by
    rcases lt_trichotomy (rankAt i) (rankAt j) with h1 | h1 | h1
    · exfalso
      have := rawAt_sidxAt_strictMono h1 hrj.1
      rw [hri.2, hrj.2, heq] at this; exact lt_irrefl _ this
    · exact h1
    · exfalso
      have := rawAt_sidxAt_strictMono h1 hri.1
      rw [hri.2, hrj.2, heq] at this; exact lt_irrefl _ this
  rw [← hri.2, ← hrj.2, hreq]

lemma and_63_eq_mod (n : Nat) : n &&& 63 = n % 64 := by
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := by norm_num
  have h64 : (64 : Nat) = 2 ^ 6 := by norm_num
  rw [h63, h64, Nat.and_two_pow_sub_one_eq_mod]

lemma and_3_eq_mod (n : Nat) : n &&& 3 = n % 4 := by
  have h3 : (3 : Nat) = 2 ^ 2 - 1 := by norm_num
  have h4 : (4 : Nat) = 2 ^ 2 := by norm_num
  rw [h3, h4, Nat.and_two_pow_sub_one_eq_mod]

lemma add_mul_div_step {a b q : Nat} (hb : 0 < b) (ha : a < b) : (a + b * q) / b = q := by
  rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha, Nat.zero_add]

lemma packRaw_col {c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 : Nat} (hc : c < 64) :
    packRaw c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 &&& 63 = c := by
  rw [and_63_eq_mod]
  unfold packRaw
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

lemma packRaw_div64 {c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 : Nat} (hc : c < 64) :
    packRaw c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 / 64 =
      a0 + 4 * (a1 + 4 * (a2 + 4 * (a3 + 4 * (a4 + 4 * (d0 + 4 * (d1 + 4 * (d2 + 4 * (d3 + 4 * d4)))))))) :=
  add_mul_div_step (by omega) hc

lemma packRaw_getAd {c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 : Nat}
    (hc : c < 64) (ha0 : a0 < 4) (ha1 : a1 < 4) (ha2 : a2 < 4) (ha3 : a3 < 4) (ha4 : a4 < 4)
    (k : Nat) (hk : k < 5) :
    getAd (packRaw c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4) k =
      match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4 := by
  have hd0 := packRaw_div64 (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
    (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3) (d4 := d4) hc
  have hdiv : ∀ n m, n / (m * 4) = (n / m) / 4 := fun n m => (Nat.div_div_eq_div_mul n m 4).symm
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · simp only [getAd, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (6 + 2 * 0) = 64 by norm_num, hd0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
  · simp only [getAd, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (6 + 2 * 1) = 64 * 4 by norm_num, hdiv, hd0, add_mul_div_step (by omega) ha0,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
  · simp only [getAd, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (6 + 2 * 2) = 64 * 4 * 4 by norm_num, hdiv, hdiv, hd0,
        add_mul_div_step (by omega) ha0, add_mul_div_step (by omega) ha1,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
  · simp only [getAd, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (6 + 2 * 3) = 64 * 4 * 4 * 4 by norm_num, hdiv, hdiv, hdiv, hd0,
        add_mul_div_step (by omega) ha0, add_mul_div_step (by omega) ha1, add_mul_div_step (by omega) ha2,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha3]
  · simp only [getAd, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (6 + 2 * 4) = 64 * 4 * 4 * 4 * 4 by norm_num, hdiv, hdiv, hdiv, hdiv, hd0,
        add_mul_div_step (by omega) ha0, add_mul_div_step (by omega) ha1, add_mul_div_step (by omega) ha2,
        add_mul_div_step (by omega) ha3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha4]

lemma packRaw_getDg {c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 : Nat}
    (hc : c < 64) (ha0 : a0 < 4) (ha1 : a1 < 4) (ha2 : a2 < 4) (ha3 : a3 < 4) (ha4 : a4 < 4)
    (hd0 : d0 < 4) (hd1 : d1 < 4) (hd2 : d2 < 4) (hd3 : d3 < 4) (hd4 : d4 < 4)
    (k : Nat) (hk : k < 5) :
    getDg (packRaw c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4) k =
      match k with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => d4 := by
  have hdiv : ∀ n m, n / (m * 4) = (n / m) / 4 := fun n m => (Nat.div_div_eq_div_mul n m 4).symm
  have hbase : packRaw c a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 / 65536 =
      d0 + 4 * (d1 + 4 * (d2 + 4 * (d3 + 4 * d4))) := by
    rw [show (65536 : Nat) = 64 * 4 * 4 * 4 * 4 * 4 by norm_num, hdiv, hdiv, hdiv, hdiv, hdiv,
        packRaw_div64 hc, add_mul_div_step (by omega) ha0, add_mul_div_step (by omega) ha1,
        add_mul_div_step (by omega) ha2, add_mul_div_step (by omega) ha3, add_mul_div_step (by omega) ha4]
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · simp only [getDg, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (16 + 2 * 0) = 65536 by norm_num, hbase, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
  · simp only [getDg, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (16 + 2 * 1) = 65536 * 4 by norm_num, hdiv, hbase, add_mul_div_step (by omega) hd0,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1]
  · simp only [getDg, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (16 + 2 * 2) = 65536 * 4 * 4 by norm_num, hdiv, hdiv, hbase,
        add_mul_div_step (by omega) hd0, add_mul_div_step (by omega) hd1,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2]
  · simp only [getDg, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (16 + 2 * 3) = 65536 * 4 * 4 * 4 by norm_num, hdiv, hdiv, hdiv, hbase,
        add_mul_div_step (by omega) hd0, add_mul_div_step (by omega) hd1, add_mul_div_step (by omega) hd2,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd3]
  · simp only [getDg, and_3_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (16 + 2 * 4) = 65536 * 4 * 4 * 4 * 4 by norm_num, hdiv, hdiv, hdiv, hdiv, hbase,
        add_mul_div_step (by omega) hd0, add_mul_div_step (by omega) hd1, add_mul_div_step (by omega) hd2,
        add_mul_div_step (by omega) hd3, Nat.mod_eq_of_lt hd4]

lemma getBit_lt_two (c k : Nat) : getBit c k < 2 := by
  unfold getBit
  have : (c >>> k) &&& 1 ≤ 1 := Nat.and_le_right
  omega

lemma nextU_lt_three {st bit r : Nat} (h : nextU st bit = some r) : r < 3 := by
  unfold nextU at h
  split_ifs at h <;> simp at h <;> omega

lemma stepRaw_col {s nc r : Nat} (hnc : nc < 64) (h : stepRaw s nc = some r) : r &&& 63 = nc := by
  dsimp only [stepRaw] at h
  split_ifs at h
  cases h0 : nextU (getAd s 0) (getBit nc 0) with
  | none => rw [h0] at h; simp at h
  | some _ =>
    rw [h0] at h
    cases h1 : nextU (getAd s 1) (getBit nc 1) <;>
    cases h2 : nextU (getAd s 2) (getBit nc 2) <;>
    cases h3 : nextU (getAd s 3) (getBit nc 3) <;>
    cases h4 : nextU (getAd s 4) (getBit nc 4) <;>
    cases h5 : nextU (getDg s 4) (getBit nc 5) <;>
    cases h6 : nextU (getDg s 0) (getBit nc 1) <;>
    cases h7 : nextU (getDg s 1) (getBit nc 2) <;>
    cases h8 : nextU (getDg s 2) (getBit nc 3) <;>
    cases h9 : nextU (getDg s 3) (getBit nc 4) <;>
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
    subst h
    exact packRaw_col hnc

lemma and_63_lt (n : Nat) : n &&& 63 < 64 := by
  have : n &&& 63 ≤ 63 := Nat.and_le_right
  omega

lemma initRaw_col {c : Nat} (hc : c < 64) : initRaw c &&& 63 = c :=
  packRaw_col hc

lemma cert_init {c : Nat} (hc : c < 64) :
    initAt c < 400 ∧ rawAt (initAt c) = initRaw c ∧ isInitAt (initAt c) = true := by
  have h := (Bool.and_eq_true _ _).mp hInits
  have h1 := allRange_spec _ 8 0 64 h.1 c (Nat.zero_le _) hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

lemma cert_isInit_iff {v : Nat} (hv : v < 400) :
    isInitAt v = true ↔ ∃ c < 64, rawAt v = initRaw c := by
  constructor
  · intro hi
    have h := (Bool.and_eq_true _ _).mp hInits
    have h2 := allRange_spec _ 10 0 400 h.2 v (Nat.zero_le _) hv
    dsimp only at h2
    simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    refine ⟨rawAt v &&& 63, h2.1, ?_⟩
    have h3 : rawAt (initAt (rawAt v &&& 63)) = initRaw (rawAt v &&& 63) := (cert_init h2.1).2.1
    rw [h2.2] at h3
    exact h3
  · rintro ⟨c, hc, hraw⟩
    have hci := cert_init hc
    have heq : v = initAt c := rawAt_injective hv hci.1 (hraw.trans hci.2.1.symm)
    rw [heq]; exact hci.2.2

lemma cert_fwd {u nc r : Nat} (hu : u < 400) (hnc : nc < 64) (hstep : stepRaw (rawAt u) nc = some r) :
    ∃ v < 400, rawAt v = r ∧ (if u = v then slAt v = true else u < v ∧ u ∈ predsAt v) := by
  have h1 := allRange_spec _ 10 0 400 hFwd u (Nat.zero_le _) hu
  have h2 := allRange_spec _ 8 0 64 h1 nc (Nat.zero_le _) hnc
  rw [hstep] at h2
  dsimp only at h2
  cases hf : findIdx r with
  | none => rw [hf] at h2; simp at h2
  | some v =>
    rw [hf] at h2
    dsimp only at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    refine ⟨v, h2.1.1, h2.1.2, ?_⟩
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte] at h2 ⊢
      exact h2.2
    · simp only [huv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
      exact ⟨h2.2.1, memSorted_mem u (predsAt v) h2.2.2⟩

lemma cert_bwd {v : Nat} (hv : v < 400) :
    (predsAt v).Nodup ∧
    (∀ u ∈ predsAt v, u < v ∧ stepRaw (rawAt u) (rawAt v &&& 63) = some (rawAt v)) ∧
    (slAt v = true → stepRaw (rawAt v) (rawAt v &&& 63) = some (rawAt v)) := by
  have h := allRange_spec _ 10 0 400 hBwd v (Nat.zero_le _) hv
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have ⟨hp, hlt⟩ := listStrictIncBelow_spec v (predsAt v) h.1.1
  refine ⟨hp.imp (fun h => ne_of_lt h), ?_, ?_⟩
  · intro u hu
    exact ⟨hlt u hu, h.2 u hu⟩
  · intro hsl
    have := h.1.2
    simpa [hsl] using this

/-! ### Part 4: Equivalence between `IsSolution` and the column DFA -/

def encodeCol (c : Fin 6 → Fin 2) : Nat :=
  (c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val + 16 * (c 4).val + 32 * (c 5).val

def decodeCol (n : Nat) : Fin 6 → Fin 2 :=
  fun i => ⟨getBit n i.val, getBit_lt_two n i.val⟩

lemma encodeCol_lt (c : Fin 6 → Fin 2) : encodeCol c < 64 := by
  have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
  have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt
  unfold encodeCol; omega

lemma getBit_encodeCol (c : Fin 6 → Fin 2) (i : Fin 6) : getBit (encodeCol c) i.val = (c i).val := by
  have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
  have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt
  unfold getBit encodeCol
  fin_cases i <;> simp [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] <;> omega

lemma decodeCol_encodeCol (c : Fin 6 → Fin 2) : decodeCol (encodeCol c) = c := by
  funext i; apply Fin.ext; exact getBit_encodeCol c i

lemma encodeCol_decodeCol {n : Nat} (hn : n < 64) : encodeCol (decodeCol n) = n := by
  unfold encodeCol decodeCol getBit
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  change n / 1 % 2 + 2 * (n / 2 % 2) + 4 * (n / 4 % 2) + 8 * (n / 8 % 2) + 16 * (n / 16 % 2) + 32 * (n / 32 % 2) = n
  omega

lemma bitmask_le_iff : ∀ u < 64, ∀ v < 64, (u &&& (63 - v)) = 0 ↔ ∀ k < 6, getBit u k ≤ getBit v k := by
  decide

lemma col_le_iff_bitmask (u v : Fin 6 → Fin 2) :
    (∀ i : Fin 6, u i ≤ v i) ↔ (encodeCol u &&& (63 - encodeCol v)) = 0 := by
  rw [bitmask_le_iff _ (encodeCol_lt u) _ (encodeCol_lt v)]
  constructor
  · intro h k hk
    have := h ⟨k, hk⟩
    rw [getBit_encodeCol u ⟨k, hk⟩, getBit_encodeCol v ⟨k, hk⟩]
    exact this
  · intro h i
    have := h i.val i.isLt
    rw [getBit_encodeCol u i, getBit_encodeCol v i] at this
    exact this

def runU : Nat → List Nat → Option Nat
  | st, [] => some st
  | st, x :: xs => (nextU st x).bind (fun st' => runU st' xs)

lemma runU_append (st : Nat) (s : List Nat) (x : Nat) :
    runU st (s ++ [x]) = (runU st s).bind (fun st' => nextU st' x) := by
  induction s generalizing st with
  | nil => simp [runU]
  | cons y ys ih =>
    simp only [List.cons_append, runU]
    cases h : nextU st y with
    | none => simp
    | some st' => simp [ih]

lemma nextU_0_0 : nextU 0 0 = some 0 := rfl
lemma nextU_0_1 : nextU 0 1 = some 1 := rfl
lemma nextU_1_0 : nextU 1 0 = some 2 := rfl
lemma nextU_1_1 : nextU 1 1 = some 1 := rfl
lemma nextU_2_0 : nextU 2 0 = some 2 := rfl
lemma nextU_2_1 : nextU 2 1 = none := rfl

lemma runU_two_iff (s : List Nat) (hs : ∀ x ∈ s, x ≤ 1) :
    (runU 2 s).isSome ↔ ∀ x ∈ s, x = 0 := by
  induction s with
  | nil => simp [runU]
  | cons x xs ih =>
    have hx : x ≤ 1 := hs x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ 1 := fun y hy => hs y (by simp [hy])
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl
    · simp [runU, nextU_2_0, ih hxs]
    · simp [runU, nextU_2_1]

lemma runU_one_iff (s : List Nat) (hs : ∀ x ∈ s, x ≤ 1) :
    (runU 1 s).isSome ↔ s.Pairwise (· ≥ ·) := by
  induction s with
  | nil => simp [runU]
  | cons x xs ih =>
    have hx : x ≤ 1 := hs x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ 1 := fun y hy => hs y (by simp [hy])
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl
    · simp only [runU, nextU_1_0, Option.bind_some, List.pairwise_cons, ge_iff_le]
      rw [runU_two_iff xs hxs]
      constructor
      · intro h0
        refine ⟨fun y hy => by rw [h0 y hy], ?_⟩
        exact List.pairwise_iff_getElem.mpr (fun i j hi hj _ => by
          rw [h0 _ (List.getElem_mem hi), h0 _ (List.getElem_mem hj)])
      · intro ⟨h1, _⟩ y hy; exact Nat.eq_zero_of_le_zero (h1 y hy)
    · simp only [runU, nextU_1_1, Option.bind_some, List.pairwise_cons, ge_iff_le]
      rw [ih hxs]
      exact ⟨fun h => ⟨fun y hy => hxs y hy, h⟩, fun h => h.2⟩

lemma unimodal_iff_runU (s : List Nat) (hs : ∀ x ∈ s, x ≤ 1) :
    Unimodal s ↔ (runU 0 s).isSome := by
  induction s with
  | nil => simp [Unimodal, runU]
  | cons x xs ih =>
    have hx : x ≤ 1 := hs x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ 1 := fun y hy => hs y (by simp [hy])
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl
    · simp only [runU, nextU_0_0, Option.bind_some]
      rw [← ih hxs]
      constructor
      · rintro ⟨m, hm1, hm2⟩
        cases m with
        | zero =>
          simp only [List.drop_zero, List.pairwise_cons] at hm2
          exact ⟨0, by simp, hm2.2⟩
        | succ m' =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.pairwise_cons] at hm1 hm2
          exact ⟨m', hm1.2, hm2⟩
      · rintro ⟨m, hm1, hm2⟩
        exact ⟨m + 1, by simp [List.take_succ_cons, List.pairwise_cons, hm1], by simpa using hm2⟩
    · simp only [runU, nextU_0_1, Option.bind_some]
      rw [runU_one_iff xs hxs]
      constructor
      · rintro ⟨m, hm1, hm2⟩
        cases m with
        | zero =>
          simp only [List.drop_zero, List.pairwise_cons] at hm2
          exact hm2.2
        | succ m' =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.pairwise_cons] at hm1 hm2
          have h1 : ∀ y ∈ xs.take m', y = 1 := fun y hy => by
            have := hm1.1 y hy
            have := hxs y (List.mem_of_mem_take hy)
            omega
          rw [← List.take_append_drop m' xs, List.pairwise_append]
          refine ⟨?_, hm2, fun a ha b hb => ?_⟩
          · exact List.pairwise_iff_getElem.mpr (fun i j hi hj _ => by
              rw [h1 _ (List.getElem_mem hi), h1 _ (List.getElem_mem hj)])
          · rw [h1 a ha]; exact hxs b (List.mem_of_mem_drop hb)
      · intro hpw
        exact ⟨0, by simp, List.pairwise_cons.mpr ⟨fun y hy => hxs y hy, hpw⟩⟩

lemma adiagFrom_le_one : ∀ (l : List (Fin 6 → Fin 2)) (i : Nat) (x : Nat), x ∈ adiagFrom l i → x ≤ 1
  | [], _, _, h => by simp [adiagFrom] at h
  | c :: t, i, x, h => by
    unfold adiagFrom at h
    split_ifs at h with h1 h2
    · simp at h; subst h; exact Nat.lt_succ_iff.mp (c ⟨i, h1⟩).isLt
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.lt_succ_iff.mp (c ⟨i, h1⟩).isLt
      · exact adiagFrom_le_one t (i - 1) x h'
    · simp at h

lemma diagFrom_le_one : ∀ (l : List (Fin 6 → Fin 2)) (i : Nat) (x : Nat), x ∈ diagFrom l i → x ≤ 1
  | [], _, _, h => by simp [diagFrom] at h
  | c :: t, i, x, h => by
    unfold diagFrom at h
    split_ifs at h with h1
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.lt_succ_iff.mp (c ⟨i, h1⟩).isLt
      · exact diagFrom_le_one t (i + 1) x h'
    · simp at h

lemma adiagFrom_append (l : List (Fin 6 → Fin 2)) (c : Fin 6 → Fin 2) :
    ∀ i (hi : i < 6),
      adiagFrom (l ++ [c]) i =
        if h : i < l.length then adiagFrom l i
        else adiagFrom l i ++ [(c ⟨i - l.length, by omega⟩ : Nat)] := by
  induction l with
  | nil =>
    intro i hi
    simp only [List.nil_append, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, adiagFrom]
    split_ifs with h1 <;> simp
  | cons d t ih =>
    intro i hi
    simp only [List.cons_append, List.length_cons]
    unfold adiagFrom
    simp only [hi, ↓reduceDIte]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp only [hi0, ↓reduceIte]
      rw [ih (i - 1) (by omega)]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · congr 1
        have heq : i - 1 - t.length = i - (t.length + 1) := by omega
        simp [heq]

lemma diagFrom_append (l : List (Fin 6 → Fin 2)) (c : Fin 6 → Fin 2) :
    ∀ i,
      diagFrom (l ++ [c]) i =
        if h : i + l.length < 6 then diagFrom l i ++ [(c ⟨i + l.length, h⟩ : Nat)]
        else diagFrom l i := by
  induction l with
  | nil =>
    intro i
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    unfold diagFrom
    split_ifs with h1 <;> simp [diagFrom]
  | cons d t ih =>
    intro i
    simp only [List.cons_append, List.length_cons]
    unfold diagFrom
    by_cases hi : i < 6
    · simp only [hi, ↓reduceDIte]
      rw [ih (i + 1)]
      split_ifs with h1 h2 h2
      · congr 1
        have heq : i + 1 + t.length = i + (t.length + 1) := by omega
        simp [heq]
      · omega
      · omega
      · rfl
    · simp only [hi, ↓reduceDIte]
      have : ¬ (i + (t.length + 1) < 6) := by omega
      simp [this]

def adiagEnding (l : List (Fin 6 → Fin 2)) (r : Nat) : List Nat :=
  if r + (l.length - 1) < 6 then adiagFrom l (r + (l.length - 1))
  else adiagFrom (l.drop (r + l.length - 6)) 5

def diagEnding (l : List (Fin 6 → Fin 2)) (r : Nat) : List Nat :=
  if l.length - 1 ≤ r then diagFrom l (r - (l.length - 1))
  else diagFrom (l.drop (l.length - 1 - r)) 0

lemma adiagEnding_le_one (l : List (Fin 6 → Fin 2)) (r x : Nat) (h : x ∈ adiagEnding l r) : x ≤ 1 := by
  unfold adiagEnding at h
  split_ifs at h
  · exact adiagFrom_le_one _ _ _ h
  · exact adiagFrom_le_one _ _ _ h

lemma diagEnding_le_one (l : List (Fin 6 → Fin 2)) (r x : Nat) (h : x ∈ diagEnding l r) : x ≤ 1 := by
  unfold diagEnding at h
  split_ifs at h
  · exact diagFrom_le_one _ _ _ h
  · exact diagFrom_le_one _ _ _ h

lemma adiagEnding_singleton (c : Fin 6 → Fin 2) {r : Nat} (hr : r < 6) :
    adiagEnding [c] r = [(c ⟨r, hr⟩ : Nat)] := by
  simp only [adiagEnding, List.length_singleton, Nat.sub_self, Nat.add_zero, hr, ↓reduceIte, adiagFrom, ↓reduceDIte]
  split_ifs <;> simp

lemma diagEnding_singleton (c : Fin 6 → Fin 2) {r : Nat} (hr : r < 6) :
    diagEnding [c] r = [(c ⟨r, hr⟩ : Nat)] := by
  simp [diagEnding, diagFrom, hr]

lemma adiagEnding_append_lt {l : List (Fin 6 → Fin 2)} (hl : l ≠ []) (c : Fin 6 → Fin 2) {r : Nat} (hr : r < 5) :
    adiagEnding (l ++ [c]) r = adiagEnding l (r + 1) ++ [(c ⟨r, by omega⟩ : Nat)] := by
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
  unfold adiagEnding
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  by_cases h1 : r + l.length < 6
  · have h2 : r + 1 + (l.length - 1) < 6 := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [adiagFrom_append l c (r + l.length) h1]
    have hnot : ¬ (r + l.length < l.length) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]
    congr 1
    exact congrArg (adiagFrom l) (by omega)
  · have h2 : ¬ (r + 1 + (l.length - 1) < 6) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hd : r + (l.length + 1) - 6 = r + 1 + l.length - 6 := by omega
    rw [hd]
    have hj : r + 1 + l.length - 6 ≤ l.length := by omega
    rw [List.drop_append_of_le_length hj]
    rw [adiagFrom_append (l.drop (r + 1 + l.length - 6)) c 5 (by omega)]
    have hdl : (l.drop (r + 1 + l.length - 6)).length = 5 - r := by
      rw [List.length_drop]; omega
    have hnot : ¬ (5 < (l.drop (r + 1 + l.length - 6)).length) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; simp only [List.cons.injEq, and_true]
    exact congrArg (fun j : Fin 6 => (c j : Nat)) (Fin.ext (by simp [hdl]; omega))

lemma adiagEnding_append_five {l : List (Fin 6 → Fin 2)} (hl : l ≠ []) (c : Fin 6 → Fin 2) :
    adiagEnding (l ++ [c]) 5 = [(c ⟨5, by omega⟩ : Nat)] := by
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
  unfold adiagEnding
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have h1 : ¬ (5 + l.length < 6) := by omega
  simp only [h1, ↓reduceIte]
  have h2 : 5 + (l.length + 1) - 6 = l.length := by omega
  rw [h2, List.drop_left]
  simp [adiagFrom]

lemma diagEnding_append_zero {l : List (Fin 6 → Fin 2)} (hl : l ≠ []) (c : Fin 6 → Fin 2) :
    diagEnding (l ++ [c]) 0 = [(c ⟨0, by omega⟩ : Nat)] := by
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
  unfold diagEnding
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have h1 : ¬ (l.length ≤ 0) := by omega
  simp only [h1, ↓reduceIte, Nat.sub_zero, List.drop_left]
  simp [diagFrom]

lemma diagEnding_append_pos {l : List (Fin 6 → Fin 2)} (hl : l ≠ []) (c : Fin 6 → Fin 2) {r : Nat} (hr0 : 0 < r) (hr : r < 6) :
    diagEnding (l ++ [c]) r = diagEnding l (r - 1) ++ [(c ⟨r, hr⟩ : Nat)] := by
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
  unfold diagEnding
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  by_cases h1 : l.length ≤ r
  · have h2 : l.length - 1 ≤ r - 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [diagFrom_append l c (r - l.length)]
    have hlt : r - l.length + l.length < 6 := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    · exact congrArg (diagFrom l) (by omega)
    · simp only [List.cons.injEq, and_true]
      exact congrArg (fun j : Fin 6 => (c j : Nat)) (Fin.ext (by dsimp; omega))
  · have h2 : ¬ (l.length - 1 ≤ r - 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hd : l.length - r = l.length - 1 - (r - 1) := by omega
    rw [hd]
    have hj : l.length - 1 - (r - 1) ≤ l.length := by omega
    rw [List.drop_append_of_le_length hj]
    rw [diagFrom_append (l.drop (l.length - 1 - (r - 1))) c 0]
    have hdl : (l.drop (l.length - 1 - (r - 1))).length = r := by
      rw [List.length_drop]; omega
    have hlt : 0 + (l.drop (l.length - 1 - (r - 1))).length < 6 := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1; simp only [List.cons.injEq, and_true]
    exact congrArg (fun j : Fin 6 => (c j : Nat)) (Fin.ext (by simp [hdl]))

def runDFAAux : Nat → List (Fin 6 → Fin 2) → Option Nat
  | st, [] => some st
  | st, c :: t => (stepRaw st (encodeCol c)).bind (fun st' => runDFAAux st' t)

def runDFA : List (Fin 6 → Fin 2) → Option Nat
  | [] => none
  | c :: t => runDFAAux (initRaw (encodeCol c)) t

lemma runDFAAux_append (st : Nat) (l : List (Fin 6 → Fin 2)) (c : Fin 6 → Fin 2) :
    runDFAAux st (l ++ [c]) = (runDFAAux st l).bind (fun st' => stepRaw st' (encodeCol c)) := by
  induction l generalizing st with
  | nil => simp [runDFAAux]
  | cons d t ih =>
    simp only [List.cons_append, runDFAAux]
    cases h : stepRaw st (encodeCol d) with
    | none => simp
    | some st' => simp [ih]

lemma runDFA_append {l : List (Fin 6 → Fin 2)} (hl : l ≠ []) (c : Fin 6 → Fin 2) :
    runDFA (l ++ [c]) = (runDFA l).bind (fun st' => stepRaw st' (encodeCol c)) := by
  cases l with
  | nil => contradiction
  | cons d t => simp [runDFA, runDFAAux_append]

lemma isChain_append_singleton {α : Type} {R : α → α → Prop} {l : List α} (hl : l ≠ []) (c : α) :
    (l ++ [c]).IsChain R ↔ l.IsChain R ∧ R (l.getLast hl) c := by
  cases l with
  | nil => contradiction
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b t' ih =>
      simp only [List.cons_append, List.isChain_cons_cons, List.getLast_cons (List.cons_ne_nil b t')]
      rw [← List.cons_append, ih b]
      tauto

lemma unimodal_of_append {s : List Nat} {x : Nat} (hs : ∀ y ∈ s ++ [x], y ≤ 1) (h : Unimodal (s ++ [x])) :
    Unimodal s := by
  rw [unimodal_iff_runU _ hs, runU_append] at h
  rw [unimodal_iff_runU _ (fun y hy => hs y (by simp [hy]))]
  cases hr : runU 0 s with
  | none => rw [hr] at h; simp at h
  | some _ => simp

lemma unimodal_singleton (x : Nat) : Unimodal [x] :=
  ⟨0, by simp, by simp⟩

lemma isSolution_append_iff {l : List (Fin 6 → Fin 2)} (hl : l ≠ []) (c : Fin 6 → Fin 2) :
    IsSolution (l ++ [c]) ↔
      IsSolution l ∧
      (∀ i : Fin 6, l.getLast hl i ≤ c i) ∧
      (∀ r (hr : r < 5), Unimodal (adiagEnding l (r + 1) ++ [(c ⟨r, by omega⟩ : Nat)])) ∧
      (∀ r (hr : r < 5), Unimodal (diagEnding l r ++ [(c ⟨r + 1, by omega⟩ : Nat)])) := by
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
  constructor
  · intro ⟨hch, ha1, ha2, hd1, hd2⟩
    rw [isChain_append_singleton hl] at hch
    refine ⟨⟨hch.1, ?_, ?_, ?_, ?_⟩, hch.2, ?_, ?_⟩
    · intro i hi
      have h := ha1 i hi
      rw [adiagFrom_append l c i hi] at h
      split_ifs at h with hlt
      · exact h
      · exact unimodal_of_append (fun y hy => by
          have h' : y ∈ adiagFrom (l ++ [c]) i := by rw [adiagFrom_append l c i hi, dif_neg hlt]; exact hy
          exact adiagFrom_le_one (l ++ [c]) i y h') h
    · intro j
      have h := ha2 j
      by_cases hj : j ≤ l.length
      · rw [List.drop_append_of_le_length hj, adiagFrom_append (l.drop j) c 5 (by omega)] at h
        split_ifs at h with hlt
        · exact h
        · exact unimodal_of_append (fun y hy => by
            have h' : y ∈ adiagFrom ((l ++ [c]).drop j) 5 := by
              rw [List.drop_append_of_le_length hj, adiagFrom_append _ c 5 (by omega), dif_neg hlt]; exact hy
            exact adiagFrom_le_one _ 5 y h') h
      · have hdrop : l.drop j = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]; exact ⟨0, by simp [adiagFrom], by simp [adiagFrom]⟩
    · intro i hi
      have h := hd1 i hi
      rw [diagFrom_append l c i] at h
      split_ifs at h with hlt
      · exact unimodal_of_append (fun y hy => by
          have h' : y ∈ diagFrom (l ++ [c]) i := by rw [diagFrom_append, dif_pos hlt]; exact hy
          exact diagFrom_le_one _ i y h') h
      · exact h
    · intro j
      have h := hd2 j
      by_cases hj : j ≤ l.length
      · rw [List.drop_append_of_le_length hj, diagFrom_append (l.drop j) c 0] at h
        split_ifs at h with hlt
        · exact unimodal_of_append (fun y hy => by
            have h' : y ∈ diagFrom ((l ++ [c]).drop j) 0 := by
              rw [List.drop_append_of_le_length hj, diagFrom_append, dif_pos hlt]; exact hy
            exact diagFrom_le_one _ 0 y h') h
        · exact h
      · have hdrop : l.drop j = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]; exact ⟨0, by simp [diagFrom], by simp [diagFrom]⟩
    · intro r hr
      rw [← adiagEnding_append_lt hl c hr]
      unfold adiagEnding
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      split_ifs with hlt
      · exact ha1 _ hlt
      · exact ha2 _
    · intro r hr
      have hde := diagEnding_append_pos hl c (by omega) (by omega : r + 1 < 6)
      simp only [Nat.add_sub_cancel] at hde
      rw [← hde]
      unfold diagEnding
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      split_ifs with hle
      · exact hd1 _ (by omega)
      · exact hd2 _
  · rintro ⟨⟨hch, ha1, ha2, hd1, hd2⟩, hlast, hAE, hDE⟩
    refine ⟨(isChain_append_singleton hl c).mpr ⟨hch, hlast⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [adiagFrom_append l c i hi]
      split_ifs with hlt
      · exact ha1 i hi
      · have hr : i - l.length < 5 := by omega
        have h := hAE (i - l.length) hr
        have heq : adiagEnding l (i - l.length + 1) = adiagFrom l i := by
          unfold adiagEnding
          have h1 : i - l.length + 1 + (l.length - 1) < 6 := by omega
          simp only [h1, ↓reduceIte]
          congr 1; omega
        rw [heq] at h; exact h
    · intro j
      by_cases hj : j < l.length
      · rw [List.drop_append_of_le_length (by omega), adiagFrom_append (l.drop j) c 5 (by omega)]
        split_ifs with hlt
        · exact ha2 j
        · have hdl : (l.drop j).length = l.length - j := List.length_drop
          have hr : 5 - (l.drop j).length < 5 := by omega
          have h := hAE (5 - (l.drop j).length) hr
          have heq : adiagEnding l (5 - (l.drop j).length + 1) = adiagFrom (l.drop j) 5 := by
            unfold adiagEnding
            by_cases h1 : 5 - (l.drop j).length + 1 + (l.length - 1) < 6
            · have hj0 : j = 0 := by omega
              subst hj0
              simp only [List.drop_zero] at h1 ⊢
              rw [if_pos h1]
              congr 1; omega
            · simp only [h1, ↓reduceIte]
              congr 2; omega
          rw [heq] at h; exact h
      · by_cases hj2 : j = l.length
        · subst hj2
          rw [List.drop_left]; simp only [adiagFrom, show (5 : Nat) < 6 by omega, ↓reduceDIte, show (5 : Nat) ≠ 0 by omega, ↓reduceIte]
          exact unimodal_singleton _
        · have hdrop : (l ++ [c]).drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
          rw [hdrop]; exact ⟨0, by simp [adiagFrom], by simp [adiagFrom]⟩
    · intro i hi
      rw [diagFrom_append l c i]
      split_ifs with hlt
      · have hr : i + l.length - 1 < 5 := by omega
        have h := hDE (i + l.length - 1) hr
        have heq1 : diagEnding l (i + l.length - 1) = diagFrom l i := by
          unfold diagEnding
          have h1 : l.length - 1 ≤ i + l.length - 1 := by omega
          simp only [h1, ↓reduceIte]; congr 1; omega
        rw [heq1] at h
        convert h using 2
        simp only [List.cons.injEq, and_true]
        exact congrArg (fun x : Fin 6 => (c x : Nat)) (Fin.ext (by dsimp; omega))
      · exact hd1 i hi
    · intro j
      by_cases hj : j < l.length
      · rw [List.drop_append_of_le_length (by omega), diagFrom_append (l.drop j) c 0]
        split_ifs with hlt
        · have hdl : (l.drop j).length = l.length - j := List.length_drop
          have hr : (l.drop j).length - 1 < 5 := by omega
          have h := hDE ((l.drop j).length - 1) hr
          have heq1 : diagEnding l ((l.drop j).length - 1) = diagFrom (l.drop j) 0 := by
            unfold diagEnding
            by_cases h1 : l.length - 1 ≤ (l.drop j).length - 1
            · have hj0 : j = 0 := by omega
              subst hj0; simp only [List.drop_zero] at h1 ⊢
              rw [if_pos h1]; congr 1; simp
            · simp only [h1, ↓reduceIte]; congr 2; omega
          rw [heq1] at h
          convert h using 2
          simp only [List.cons.injEq, and_true]
          exact congrArg (fun x : Fin 6 => (c x : Nat)) (Fin.ext (by dsimp; omega))
        · exact hd2 j
      · by_cases hj2 : j = l.length
        · subst hj2; rw [List.drop_left]; simp [diagFrom]; exact unimodal_singleton _
        · have hdrop : (l ++ [c]).drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
          rw [hdrop]; exact ⟨0, by simp [diagFrom], by simp [diagFrom]⟩

lemma dfa_master (l : List (Fin 6 → Fin 2)) (hl : l ≠ []) :
    (IsSolution l ↔ (runDFA l).isSome) ∧
    ∀ s, runDFA l = some s →
      (s &&& 63 = encodeCol (l.getLast hl)) ∧
      (∀ k < 5, runU 0 (adiagEnding l (k + 1)) = some (getAd s k)) ∧
      (∀ k < 5, runU 0 (diagEnding l k) = some (getDg s k)) ∧
      (∃ v < 400, rawAt v = s) := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l' c ih =>
    by_cases hl' : l' = []
    · subst hl'
      simp only [List.nil_append, List.getLast_singleton]
      have hsol : IsSolution [c] := by
        refine ⟨by simp, fun i hi => ?_, fun j => ?_, fun i hi => ?_, fun j => ?_⟩
        · simp only [adiagFrom, hi, ↓reduceDIte]; split_ifs <;> exact unimodal_singleton _
        · cases j with
          | zero => simp [adiagFrom]; exact unimodal_singleton _
          | succ j' => simp [adiagFrom]; exact ⟨0, by simp, by simp⟩
        · simp [diagFrom, hi]; exact unimodal_singleton _
        · cases j with
          | zero => simp [diagFrom]; exact unimodal_singleton _
          | succ j' => simp [diagFrom]; exact ⟨0, by simp, by simp⟩
      have hrun : runDFA [c] = some (initRaw (encodeCol c)) := rfl
      refine ⟨by simp [hsol, hrun], ?_⟩
      intro s hs
      rw [hrun] at hs; injection hs with hs; subst hs
      have hc := encodeCol_lt c
      have hgb : ∀ k, getBit (encodeCol c) k < 4 := fun k => lt_trans (getBit_lt_two _ _) (by omega)
      refine ⟨packRaw_col hc, ?_, ?_, ?_⟩
      · intro k hk
        rw [adiagEnding_singleton c (by omega), initRaw, packRaw_getAd hc (hgb 1) (hgb 2) (hgb 3) (hgb 4) (hgb 5) k hk]
        simp only [runU]
        have hb : ∀ j : Fin 6, nextU 0 (c j).val = some (getBit (encodeCol c) j.val) := by
          intro j; rw [getBit_encodeCol]; have := (c j).isLt
          have h01 : (c j).val = 0 ∨ (c j).val = 1 := by omega
          rcases h01 with h | h <;> simp [h, nextU_0_0, nextU_0_1]
        have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl
        · exact hb 1
        · exact hb 2
        · exact hb 3
        · exact hb 4
        · exact hb 5
      · intro k hk
        rw [diagEnding_singleton c (by omega), initRaw,
            packRaw_getDg hc (hgb 1) (hgb 2) (hgb 3) (hgb 4) (hgb 5) (hgb 0) (hgb 1) (hgb 2) (hgb 3) (hgb 4) k hk]
        simp only [runU]
        have hb : ∀ j : Fin 6, nextU 0 (c j).val = some (getBit (encodeCol c) j.val) := by
          intro j; rw [getBit_encodeCol]; have := (c j).isLt
          have h01 : (c j).val = 0 ∨ (c j).val = 1 := by omega
          rcases h01 with h | h <;> simp [h, nextU_0_0, nextU_0_1]
        have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl
        · exact hb 0
        · exact hb 1
        · exact hb 2
        · exact hb 3
        · exact hb 4
      · have hci := cert_init hc
        exact ⟨initAt (encodeCol c), hci.1, hci.2.1⟩
    · have ⟨hiff', hinv'⟩ := ih hl'
      have hrun_app := runDFA_append hl' c
      have hnc := encodeCol_lt c
      have hgb_c : ∀ j : Fin 6, getBit (encodeCol c) j.val = (c j).val := getBit_encodeCol c
      constructor
      · rw [isSolution_append_iff hl' c, hiff', hrun_app]
        cases hr : runDFA l' with
        | none => simp
        | some s' =>
          have ⟨hcol', had', hdg', _⟩ := hinv' s' hr
          simp only [Option.isSome_some, true_and, Option.bind_some]
          have hAE_iff : (∀ r (hr : r < 5), Unimodal (adiagEnding l' (r + 1) ++ [(c ⟨r, by omega⟩ : Nat)])) ↔
              (∀ r < 5, (nextU (getAd s' r) (getBit (encodeCol c) r)).isSome) := by
            have h1 : ∀ r (hr : r < 5), Unimodal (adiagEnding l' (r + 1) ++ [(c ⟨r, by omega⟩ : Nat)]) ↔
                (nextU (getAd s' r) (getBit (encodeCol c) r)).isSome := by
              intro r hr
              have hle : ∀ x ∈ adiagEnding l' (r + 1) ++ [(c ⟨r, by omega⟩ : Nat)], x ≤ 1 := by
                intro x hx
                rcases List.mem_append.mp hx with hx1 | hx2
                · exact adiagEnding_le_one l' (r + 1) x hx1
                · simp at hx2; subst hx2; exact Nat.lt_succ_iff.mp (c ⟨r, by omega⟩).isLt
              rw [unimodal_iff_runU _ hle, runU_append, had' r hr, Option.bind_some, hgb_c ⟨r, by omega⟩]
            exact ⟨fun h r hr => (h1 r hr).mp (h r hr), fun h r hr => (h1 r hr).mpr (h r hr)⟩
          have hDE_iff : (∀ r (hr : r < 5), Unimodal (diagEnding l' r ++ [(c ⟨r + 1, by omega⟩ : Nat)])) ↔
              (∀ r < 5, (nextU (getDg s' r) (getBit (encodeCol c) (r + 1))).isSome) := by
            have h1 : ∀ r (hr : r < 5), Unimodal (diagEnding l' r ++ [(c ⟨r + 1, by omega⟩ : Nat)]) ↔
                (nextU (getDg s' r) (getBit (encodeCol c) (r + 1))).isSome := by
              intro r hr
              have hle : ∀ x ∈ diagEnding l' r ++ [(c ⟨r + 1, by omega⟩ : Nat)], x ≤ 1 := by
                intro x hx
                rcases List.mem_append.mp hx with hx1 | hx2
                · exact diagEnding_le_one l' r x hx1
                · simp at hx2; subst hx2; exact Nat.lt_succ_iff.mp (c ⟨r + 1, by omega⟩).isLt
              rw [unimodal_iff_runU _ hle, runU_append, hdg' r hr, Option.bind_some, hgb_c ⟨r + 1, by omega⟩]
            exact ⟨fun h r hr => (h1 r hr).mp (h r hr), fun h r hr => (h1 r hr).mpr (h r hr)⟩
          rw [col_le_iff_bitmask, ← hcol', hAE_iff, hDE_iff]
          dsimp only [stepRaw]
          by_cases hmask : (s' &&& 63 &&& (63 - encodeCol c)) = 0
          · simp only [hmask, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            constructor
            · rintro ⟨ha, hd⟩
              rcases Option.isSome_iff_exists.mp (ha 0 (by omega)) with ⟨_, ha0⟩
              rcases Option.isSome_iff_exists.mp (ha 1 (by omega)) with ⟨_, ha1⟩
              rcases Option.isSome_iff_exists.mp (ha 2 (by omega)) with ⟨_, ha2⟩
              rcases Option.isSome_iff_exists.mp (ha 3 (by omega)) with ⟨_, ha3⟩
              rcases Option.isSome_iff_exists.mp (ha 4 (by omega)) with ⟨_, ha4⟩
              rcases Option.isSome_iff_exists.mp (hd 0 (by omega)) with ⟨_, hd0⟩
              rcases Option.isSome_iff_exists.mp (hd 1 (by omega)) with ⟨_, hd1⟩
              rcases Option.isSome_iff_exists.mp (hd 2 (by omega)) with ⟨_, hd2⟩
              rcases Option.isSome_iff_exists.mp (hd 3 (by omega)) with ⟨_, hd3⟩
              rcases Option.isSome_iff_exists.mp (hd 4 (by omega)) with ⟨_, hd4⟩
              simp [ha0, ha1, ha2, ha3, ha4, hd0, hd1, hd2, hd3, hd4]
            · intro hsome
              cases ha0 : nextU (getAd s' 0) (getBit (encodeCol c) 0) with
              | none => rw [ha0] at hsome; simp at hsome
              | some _ =>
                rw [ha0] at hsome
                cases ha1 : nextU (getAd s' 1) (getBit (encodeCol c) 1) <;>
                cases ha2 : nextU (getAd s' 2) (getBit (encodeCol c) 2) <;>
                cases ha3 : nextU (getAd s' 3) (getBit (encodeCol c) 3) <;>
                cases ha4 : nextU (getAd s' 4) (getBit (encodeCol c) 4) <;>
                cases hd4 : nextU (getDg s' 4) (getBit (encodeCol c) 5) <;>
                cases hd0 : nextU (getDg s' 0) (getBit (encodeCol c) 1) <;>
                cases hd1 : nextU (getDg s' 1) (getBit (encodeCol c) 2) <;>
                cases hd2 : nextU (getDg s' 2) (getBit (encodeCol c) 3) <;>
                cases hd3 : nextU (getDg s' 3) (getBit (encodeCol c) 4) <;>
                simp [ha1, ha2, ha3, ha4, hd0, hd1, hd2, hd3, hd4] at hsome
                constructor
                · intro r hr
                  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [ha0, ha1, ha2, ha3, ha4]
                · intro r hr
                  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hd0, hd1, hd2, hd3, hd4]
          · have hne : (s' &&& 63 &&& (63 - encodeCol c) != 0) = true := bne_iff_ne.mpr hmask
            simp [hmask, hne]
      · intro s hs
        rw [hrun_app] at hs
        cases hr : runDFA l' with
        | none => rw [hr] at hs; simp at hs
        | some s' =>
          rw [hr, Option.bind_some] at hs
          have ⟨_, had', hdg', ⟨u, hu, hrawu⟩⟩ := hinv' s' hr
          have hstep := hs
          dsimp only [stepRaw] at hs
          split_ifs at hs
          cases ha0 : nextU (getAd s' 0) (getBit (encodeCol c) 0) with
          | none => rw [ha0] at hs; simp at hs
          | some _ =>
            rw [ha0] at hs
            cases ha1 : nextU (getAd s' 1) (getBit (encodeCol c) 1) <;>
            cases ha2 : nextU (getAd s' 2) (getBit (encodeCol c) 2) <;>
            cases ha3 : nextU (getAd s' 3) (getBit (encodeCol c) 3) <;>
            cases ha4 : nextU (getAd s' 4) (getBit (encodeCol c) 4) <;>
            cases hd4 : nextU (getDg s' 4) (getBit (encodeCol c) 5) <;>
            cases hd0 : nextU (getDg s' 0) (getBit (encodeCol c) 1) <;>
            cases hd1 : nextU (getDg s' 1) (getBit (encodeCol c) 2) <;>
            cases hd2 : nextU (getDg s' 2) (getBit (encodeCol c) 3) <;>
            cases hd3 : nextU (getDg s' 3) (getBit (encodeCol c) 4) <;>
            simp [ha1, ha2, ha3, ha4, hd0, hd1, hd2, hd3, hd4] at hs
            subst hs
            have hlt3 : ∀ {x y z}, nextU x y = some z → z < 4 := fun h => lt_trans (nextU_lt_three h) (by omega)
            have hgb4 : ∀ k, getBit (encodeCol c) k < 4 := fun k => lt_trans (getBit_lt_two _ _) (by omega)
            refine ⟨by rw [List.getLast_append_singleton]; exact packRaw_col hnc, ?_, ?_, ?_⟩
            · intro k hk
              rw [packRaw_getAd hnc (hlt3 ha1) (hlt3 ha2) (hlt3 ha3) (hlt3 ha4) (hgb4 5) k hk]
              have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hcase with rfl | rfl | rfl | rfl | rfl
              · rw [adiagEnding_append_lt hl' c (by omega), runU_append, had' 1 (by omega), Option.bind_some, ← hgb_c ⟨1, by omega⟩]; exact ha1
              · rw [adiagEnding_append_lt hl' c (by omega), runU_append, had' 2 (by omega), Option.bind_some, ← hgb_c ⟨2, by omega⟩]; exact ha2
              · rw [adiagEnding_append_lt hl' c (by omega), runU_append, had' 3 (by omega), Option.bind_some, ← hgb_c ⟨3, by omega⟩]; exact ha3
              · rw [adiagEnding_append_lt hl' c (by omega), runU_append, had' 4 (by omega), Option.bind_some, ← hgb_c ⟨4, by omega⟩]; exact ha4
              · rw [adiagEnding_append_five hl' c]; simp only [runU]
                rw [← hgb_c ⟨5, by omega⟩]; have := getBit_lt_two (encodeCol c) 5
                have h01 : getBit (encodeCol c) 5 = 0 ∨ getBit (encodeCol c) 5 = 1 := by omega
                rcases h01 with h | h <;> simp [h, nextU_0_0, nextU_0_1]
            · intro k hk
              rw [packRaw_getDg hnc (hlt3 ha1) (hlt3 ha2) (hlt3 ha3) (hlt3 ha4) (hgb4 5)
                    (hgb4 0) (hlt3 hd0) (hlt3 hd1) (hlt3 hd2) (hlt3 hd3) k hk]
              have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hcase with rfl | rfl | rfl | rfl | rfl
              · rw [diagEnding_append_zero hl' c]; simp only [runU]
                rw [← hgb_c ⟨0, by omega⟩]; have := getBit_lt_two (encodeCol c) 0
                have h01 : getBit (encodeCol c) 0 = 0 ∨ getBit (encodeCol c) 0 = 1 := by omega
                rcases h01 with h | h <;> simp [h, nextU_0_0, nextU_0_1]
              · rw [diagEnding_append_pos hl' c (by omega) (by omega), runU_append, hdg' 0 (by omega), Option.bind_some, ← hgb_c ⟨1, by omega⟩]; exact hd0
              · rw [diagEnding_append_pos hl' c (by omega) (by omega), runU_append, hdg' 1 (by omega), Option.bind_some, ← hgb_c ⟨2, by omega⟩]; exact hd1
              · rw [diagEnding_append_pos hl' c (by omega) (by omega), runU_append, hdg' 2 (by omega), Option.bind_some, ← hgb_c ⟨3, by omega⟩]; exact hd2
              · rw [diagEnding_append_pos hl' c (by omega) (by omega), runU_append, hdg' 3 (by omega), Option.bind_some, ← hgb_c ⟨4, by omega⟩]; exact hd3
            · rw [← hrawu] at hstep
              have ⟨v, hv, hrv, _⟩ := cert_fwd hu hnc hstep
              exact ⟨v, hv, hrv⟩

/-! ### Part 5: State-indexed counting recurrence -/

def runCodesAux : Nat → List (Fin 64) → Option Nat
  | st, [] => some st
  | st, c :: t => (stepRaw st c.val).bind (fun st' => runCodesAux st' t)

def runCodes : List (Fin 64) → Option Nat
  | [] => none
  | c :: t => runCodesAux (initRaw c.val) t

lemma runCodesAux_eq (st : Nat) (cs : List (Fin 64)) :
    runCodesAux st cs = runDFAAux st (cs.map (fun c => decodeCol c.val)) := by
  induction cs generalizing st with
  | nil => rfl
  | cons c t ih =>
    simp only [runCodesAux, List.map_cons, runDFAAux, encodeCol_decodeCol c.isLt]
    cases stepRaw st c.val <;> simp [ih]

lemma runCodes_eq (cs : List (Fin 64)) :
    runCodes cs = runDFA (cs.map (fun c => decodeCol c.val)) := by
  cases cs with
  | nil => rfl
  | cons c t => simp [runCodes, runDFA, encodeCol_decodeCol c.isLt, runCodesAux_eq]

lemma runCodes_append {cs : List (Fin 64)} (hcs : cs ≠ []) (c : Fin 64) :
    runCodes (cs ++ [c]) = (runCodes cs).bind (fun st => stepRaw st c.val) := by
  rw [runCodes_eq, List.map_append, List.map_singleton, runDFA_append (by simpa using hcs),
      encodeCol_decodeCol c.isLt, ← runCodes_eq]

lemma runCodes_mem_raw {cs : List (Fin 64)} {s : Nat} (h : runCodes cs = some s) :
    ∃ v : Fin 400, rawAt v.val = s := by
  have hcs : cs ≠ [] := by intro h0; subst h0; simp [runCodes] at h
  rw [runCodes_eq] at h
  have ⟨v, hv, hrv⟩ := ((dfa_master _ (by simpa using hcs)).2 s h).2.2.2
  exact ⟨⟨v, hv⟩, hrv⟩

def stateSet (m : Nat) (v : Fin 400) : Finset (Fin (m + 1) → Fin 64) :=
  (Finset.univ : Finset (Fin (m + 1) → Fin 64)).filter
    (fun f => runCodes (List.ofFn f) = some (rawAt v.val))

def cnt (m : Nat) (v : Fin 400) : Nat := (stateSet m v).card

lemma a_succ_eq_sum_cnt (m : Nat) : a (m + 1) = ∑ v : Fin 400, cnt m v := by
  unfold a
  have heq : {l : List (Fin 6 → Fin 2) // l.length = m + 1 ∧ IsSolution l} ≃
      {f : Fin (m + 1) → Fin 64 // (runCodes (List.ofFn f)).isSome} :=
    { toFun := fun ⟨l, hlen, hsol⟩ =>
        let f : Fin (m + 1) → Fin 64 := fun i => ⟨encodeCol (l[i.val]'(by omega)), encodeCol_lt _⟩
        have hmap : (List.ofFn f).map (fun c => decodeCol c.val) = l := by
          apply List.ext_getElem (by simp [hlen])
          intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_ofFn, f, decodeCol_encodeCol]
        have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        ⟨f, by rw [runCodes_eq, hmap]; exact (dfa_master l hl).1.mp hsol⟩
      invFun := fun ⟨f, hf⟩ =>
        let l := (List.ofFn f).map (fun c => decodeCol c.val)
        have hlen : l.length = m + 1 := by simp [l]
        have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        ⟨l, hlen, (dfa_master l hl).1.mpr (by rw [← runCodes_eq]; exact hf)⟩
      left_inv := fun ⟨l, hlen, _⟩ => by
        apply Subtype.ext; dsimp
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_ofFn, decodeCol_encodeCol]
      right_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; funext i; apply Fin.ext; dsimp
        simp only [List.getElem_map, List.getElem_ofFn, encodeCol_decodeCol (f i).isLt] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hunion : (Finset.univ.filter (fun f : Fin (m + 1) → Fin 64 => (runCodes (List.ofFn f)).isSome)) =
      Finset.univ.biUnion (stateSet m) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, stateSet]
    constructor
    · intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨s, hs⟩
      rcases runCodes_mem_raw hs with ⟨v, hv⟩
      exact ⟨v, by rw [hs, hv]⟩
    · rintro ⟨v, hv⟩
      rw [hv]; simp
  rw [hunion, Finset.card_biUnion]
  · rfl
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hfu hfv
    simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfu hfv
    have hraw : rawAt u.val = rawAt v.val := Option.some.inj (hfu.symm.trans hfv)
    exact huv (Fin.ext (rawAt_injective u.isLt v.isLt hraw))

lemma cnt_zero (v : Fin 400) : cnt 0 v = if isInitAt v.val then 1 else 0 := by
  unfold cnt stateSet
  by_cases hi : isInitAt v.val = true
  · simp only [hi, ↓reduceIte]
    rcases (cert_isInit_iff v.isLt).mp hi with ⟨c, hc, hraw⟩
    have hset : (Finset.univ.filter (fun f : Fin 1 → Fin 64 => runCodes (List.ofFn f) = some (rawAt v.val))) =
        {fun _ => ⟨c, hc⟩} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, List.ofFn_succ, List.ofFn_zero,
                 runCodes, runCodesAux, Option.some.injEq]
      constructor
      · intro hf
        funext i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0; apply Fin.ext
        have hcol1 := initRaw_col (f 0).isLt
        have hcol2 := initRaw_col hc
        have : initRaw (f 0).val &&& 63 = initRaw c &&& 63 := congrArg (· &&& 63) (hf.trans hraw)
        simpa [hcol1, hcol2] using this
      · intro hf; subst hf; exact hraw.symm
    rw [hset, Finset.card_singleton]
  · have hif : isInitAt v.val = false := Bool.eq_false_iff.mpr hi
    simp only [hif, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    simp only [List.ofFn_succ, List.ofFn_zero, runCodes, runCodesAux, Option.some.injEq] at hf
    exact hi ((cert_isInit_iff v.isLt).mpr ⟨(f 0).val, (f 0).isLt, hf.symm⟩)

def predFinset (v : Fin 400) : Finset (Fin 400) :=
  (predsAt v.val).toFinset.attach.image (fun ⟨u, hu⟩ =>
    ⟨u, lt_trans ((cert_bwd v.isLt).2.1 u (List.mem_toFinset.mp hu)).1 v.isLt⟩)

lemma mem_predFinset_iff (v u : Fin 400) : u ∈ predFinset v ↔ u.val ∈ predsAt v.val := by
  unfold predFinset
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, List.mem_toFinset]
  constructor
  · rintro ⟨w, hw, hEq⟩
    have : w = u.val := congrArg Fin.val hEq
    rwa [← this]
  · intro hu
    exact ⟨u.val, hu, rfl⟩

lemma v_not_mem_predFinset (v : Fin 400) : v ∉ predFinset v := by
  rw [mem_predFinset_iff]
  intro hv
  exact lt_irrefl v.val ((cert_bwd v.isLt).2.1 v.val hv).1

lemma cnt_succ (m : Nat) (v : Fin 400) :
    cnt (m + 1) v = (if slAt v.val then cnt m v else 0) + ∑ u ∈ predFinset v, cnt m u := by
  let S_pred : Finset (Fin 400) := if slAt v.val then insert v (predFinset v) else predFinset v
  have hcard_rhs : ∑ u ∈ S_pred, cnt m u = (if slAt v.val then cnt m v else 0) + ∑ u ∈ predFinset v, cnt m u := by
    by_cases hsl : slAt v.val = true
    · simp only [S_pred, hsl, ↓reduceIte, Finset.sum_insert (v_not_mem_predFinset v)]
    · have hsf : slAt v.val = false := Bool.eq_false_iff.mpr hsl
      simp only [S_pred, hsf, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [← hcard_rhs]
  let cLast : Fin 64 := ⟨rawAt v.val &&& 63, and_63_lt _⟩
  have hbij : (stateSet (m + 1) v).card = (S_pred.biUnion (stateSet m)).card := by
    refine Finset.card_bij (fun f _ => fun i : Fin (m + 1) => f i.castSucc) ?_ ?_ ?_
    · intro f hf
      simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [List.ofFn_succ', List.concat_eq_append, runCodes_append (by simp)] at hf
      cases hr : runCodes (List.ofFn (fun i : Fin (m + 1) => f i.castSucc)) with
      | none => rw [hr] at hf; simp at hf
      | some s =>
        rw [hr, Option.bind_some] at hf
        rcases runCodes_mem_raw hr with ⟨u, hu⟩
        rw [← hu] at hf
        have ⟨w, hw, hrw, hrel⟩ := cert_fwd u.isLt (f (Fin.last (m + 1))).isLt hf
        have hweq : w = v.val := rawAt_injective hw v.isLt hrw
        subst hweq
        rw [Finset.mem_biUnion]
        refine ⟨u, ?_, by simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hr, hu]⟩
        by_cases huv : u.val = v.val
        · have huv' : u = v := Fin.ext huv
          subst huv'
          simp only [↓reduceIte] at hrel
          simp [S_pred, hrel]
        · simp only [huv, ↓reduceIte] at hrel
          have hmem : u ∈ predFinset v := (mem_predFinset_iff v u).mpr hrel.2
          by_cases hsl : slAt v.val = true <;> simp [S_pred, hsl, hmem]
    · intro f1 hf1 f2 hf2 hinit
      simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      have hlast : ∀ f, runCodes (List.ofFn f) = some (rawAt v.val) → f (Fin.last (m + 1)) = cLast := by
        intro f hf
        rw [List.ofFn_succ', List.concat_eq_append, runCodes_append (by simp)] at hf
        cases hr : runCodes (List.ofFn (fun i : Fin (m + 1) => f i.castSucc)) with
        | none => rw [hr] at hf; simp at hf
        | some s =>
          rw [hr, Option.bind_some] at hf
          exact Fin.ext (stepRaw_col (f (Fin.last (m + 1))).isLt hf).symm
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [hlast f1 hf1, hlast f2 hf2]
      · intro j; exact congrFun hinit j
    · intro g hg
      rw [Finset.mem_biUnion] at hg
      rcases hg with ⟨u, huS, hgu⟩
      simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hgu
      have hstep : stepRaw (rawAt u.val) cLast.val = some (rawAt v.val) := by
        by_cases hsl : slAt v.val = true
        · simp only [S_pred, hsl, ↓reduceIte, Finset.mem_insert] at huS
          rcases huS with huv | hmem
          · subst huv; exact (cert_bwd u.isLt).2.2 hsl
          · exact ((cert_bwd v.isLt).2.1 u.val ((mem_predFinset_iff v u).mp hmem)).2
        · have hsf : slAt v.val = false := Bool.eq_false_iff.mpr hsl
          simp only [S_pred, hsf, Bool.false_eq_true, ↓reduceIte] at huS
          exact ((cert_bwd v.isLt).2.1 u.val ((mem_predFinset_iff v u).mp huS)).2
      refine ⟨Fin.snoc (α := fun _ => Fin 64) g cLast, ?_, by funext i; exact Fin.snoc_castSucc (α := fun _ => Fin 64) cLast g i⟩
      simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.ofFn_succ', List.concat_eq_append, runCodes_append (by simp)]
      have h1 : (fun i : Fin (m + 1) => Fin.snoc (α := fun _ => Fin 64) g cLast i.castSucc) = g := by
        funext i; exact Fin.snoc_castSucc (α := fun _ => Fin 64) cLast g i
      rw [h1, hgu, Option.bind_some, Fin.snoc_last]
      exact hstep
  rw [cnt, hbij, Finset.card_biUnion]
  · rfl
  · intro u _ w _ huw
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgu hgw
    simp only [stateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hgu hgw
    exact huw (Fin.ext (rawAt_injective u.isLt w.isLt (Option.some.inj (hgu.symm.trans hgw))))

/-! ### Part 6: Power-series induction and final theorem -/

noncomputable def G (v : Fin 400) : PowerSeries ℚ := PowerSeries.mk (fun m => (cnt m v : ℚ))

noncomputable def Q_ps (v : Fin 400) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (qRaw v.val k : ℚ) - 512)

lemma coeff_zero_X_mul (P : PowerSeries ℚ) : PowerSeries.coeff 0 (X * P) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

lemma coeff_C_mul_X_pow_nat (c : ℚ) (m k : Nat) :
    PowerSeries.coeff k (PowerSeries.C c * (X : PowerSeries ℚ) ^ m) = if k = m then c else 0 := by
  rw [PowerSeries.coeff_C_mul_X_pow]

lemma coeff_C_mul_X (c : ℚ) (k : Nat) :
    PowerSeries.coeff k (PowerSeries.C c * (X : PowerSeries ℚ)) = if k = 1 then c else 0 := by
  simpa [pow_one] using coeff_C_mul_X_pow_nat c 1 k

lemma coeff_one_sub_X_pow_seven (k : Nat) :
    PowerSeries.coeff k ((1 - X : PowerSeries ℚ) ^ 7) = (binom7Off k : ℚ) - 64 := by
  have hexp : (1 - X : PowerSeries ℚ) ^ 7 =
      PowerSeries.C 1 - PowerSeries.C 7 * X + PowerSeries.C 21 * X ^ 2 - PowerSeries.C 35 * X ^ 3 +
      PowerSeries.C 35 * X ^ 4 - PowerSeries.C 21 * X ^ 5 + PowerSeries.C 7 * X ^ 6 - PowerSeries.C 1 * X ^ 7 := by
    simp only [map_one, map_ofNat]; ring
  rw [hexp]
  simp only [map_sub, map_add, PowerSeries.coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow_nat]
  by_cases hk : k < 8
  · interval_cases k <;> simp [binom7Off] <;> norm_num
  · have hb : binom7Off k = 64 := by
      cases k with
      | zero => omega
      | succ k1 => cases k1 with
        | zero => omega
        | succ k2 => cases k2 with
          | zero => omega
          | succ k3 => cases k3 with
            | zero => omega
            | succ k4 => cases k4 with
              | zero => omega
              | succ k5 => cases k5 with
                | zero => omega
                | succ k6 => cases k6 with
                  | zero => omega
                  | succ k7 => cases k7 with
                    | zero => omega
                    | succ _ => rfl
    rw [hb]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
          show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega]

lemma G_eq (v : Fin 400) :
    (1 - (if slAt v.val then X else 0)) * G v =
      (if isInitAt v.val then (1 : PowerSeries ℚ) else 0) + ∑ u ∈ predFinset v, X * G u := by
  ext k
  cases k with
  | zero =>
    by_cases hsl : slAt v.val = true <;> by_cases hini : isInitAt v.val = true <;>
    simp [G, hsl, hini, cnt_zero, coeff_zero_X_mul]
  | succ m =>
    have hX : ∀ (P : PowerSeries ℚ), PowerSeries.coeff (m + 1) (X * P) = PowerSeries.coeff m P :=
      fun P => PowerSeries.coeff_succ_X_mul m P
    by_cases hsl : slAt v.val = true
    · simp only [hsl, ↓reduceIte, sub_mul, one_mul, map_sub, map_add, map_sum, hX, G, PowerSeries.coeff_mk,
                 cnt_succ m v, Nat.cast_add, Nat.cast_sum]
      by_cases hini : isInitAt v.val = true <;> simp [hini, PowerSeries.coeff_one]
    · have hsf : slAt v.val = false := Bool.eq_false_iff.mpr hsl
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, map_add, map_sum, hX, G, PowerSeries.coeff_mk,
                 cnt_succ m v, zero_add, Nat.cast_sum]
      by_cases hini : isInitAt v.val = true <;> simp [hini, PowerSeries.coeff_one]

lemma Q_ps_eq (v : Fin 400) :
    (1 - (if slAt v.val then X else 0)) * Q_ps v =
      (if isInitAt v.val then (1 - X : PowerSeries ℚ) ^ 7 else 0) + ∑ u ∈ predFinset v, X * Q_ps u := by
  have hQ1 := (Bool.and_eq_true _ _).mp hQ
  have hQv := allRange_spec _ 10 0 400 hQ1.1 v.val (Nat.zero_le _) v.isLt
  have hnd := (cert_bwd v.isLt).1
  have hlen : (predsAt v.val).length = (predFinset v).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    unfold predFinset
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach]
  have hsum_preds : ∀ k, (sumPreds k (predsAt v.val) : ℚ) = ∑ u ∈ predFinset v, (qShiftRaw u.val k : ℚ) := by
    intro k
    rw [sumPreds_eq_sum k (predsAt v.val) hnd, Nat.cast_sum]
    unfold predFinset
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (congrArg Fin.val h))]
    rw [← Finset.sum_attach (predsAt v.val).toFinset (fun u => (qShiftRaw u k : ℚ))]
  ext k
  have hX_Q : ∀ (u : Fin 400), PowerSeries.coeff k (X * Q_ps u) = (qShiftRaw u.val k : ℚ) - 512 := by
    intro u
    cases k with
    | zero => simp [Q_ps, qShiftRaw, coeff_zero_X_mul]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp [Q_ps, qShiftRaw]
  have hLHS : PowerSeries.coeff k ((1 - (if slAt v.val then X else 0)) * Q_ps v) =
      ((qRaw v.val k : ℚ) - 512) - (if slAt v.val then (qShiftRaw v.val k : ℚ) - 512 else 0) := by
    by_cases hsl : slAt v.val = true
    · rw [if_pos hsl, if_pos hsl, sub_mul, one_mul, map_sub, hX_Q v]
      simp [Q_ps]
    · rw [if_neg hsl, if_neg hsl, sub_zero, one_mul, sub_zero]
      simp [Q_ps]
  have hRHS : PowerSeries.coeff k ((if isInitAt v.val then (1 - X : PowerSeries ℚ) ^ 7 else 0) +
      ∑ u ∈ predFinset v, X * Q_ps u) =
      (if isInitAt v.val then (binom7Off k : ℚ) - 64 else 0) +
      (∑ u ∈ predFinset v, ((qShiftRaw u.val k : ℚ) - 512)) := by
    rw [map_add, map_sum]
    congr 1
    · by_cases hini : isInitAt v.val = true
      · simp [hini, coeff_one_sub_X_pow_seven]
      · simp [hini]
    · exact Finset.sum_congr rfl (fun u _ => hX_Q u)
  rw [hLHS, hRHS, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hsum_preds k]
  by_cases hk : k < 12
  · have hnat := allRange_spec _ 5 0 12 hQv k (Nat.zero_le _) hk
    simp only [beq_iff_eq] at hnat
    have hq : (qRaw v.val k : ℚ) + 512 * ((predFinset v).card : ℚ) + 64 =
        (if slAt v.val then (qShiftRaw v.val k : ℚ) else 512) +
        (if isInitAt v.val then (binom7Off k : ℚ) else 64) +
        (sumPreds k (predsAt v.val) : ℚ) := by
      have hcast : ((qRaw v.val k + 512 * (predsAt v.val).length + 64 : Nat) : ℚ) =
          (((if slAt v.val then qShiftRaw v.val k else 512) +
            (if isInitAt v.val then binom7Off k else 64) + sumPreds k (predsAt v.val) : Nat) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [← hlen]
      by_cases hsl : slAt v.val = true <;> by_cases hini : isInitAt v.val = true <;>
        simp [hsl, hini] at hcast ⊢ <;> linarith
    by_cases hsl : slAt v.val = true <;> by_cases hini : isInitAt v.val = true <;>
      simp [hsl, hini] at hq ⊢ <;> linarith
  · have hqr : ∀ w, qRaw w k = 512 := fun w => by unfold qRaw; simp [show ¬ (k < 11) by omega]
    have hqs : ∀ w, qShiftRaw w k = 512 := fun w => by
      unfold qShiftRaw; simp [show (k == 0) = false by exact beq_false_of_ne (by omega), qRaw, show ¬ (k - 1 < 11) by omega]
    have hsp : (sumPreds k (predsAt v.val) : ℚ) = (predFinset v).card * 512 := by
      rw [hsum_preds k]
      simp [hqs, Finset.sum_const, nsmul_eq_mul]
    have hb : binom7Off k = 64 := by
      cases k with
      | zero => omega
      | succ k1 => cases k1 with
        | zero => omega
        | succ k2 => cases k2 with
          | zero => omega
          | succ k3 => cases k3 with
            | zero => omega
            | succ k4 => cases k4 with
              | zero => omega
              | succ k5 => cases k5 with
                | zero => omega
                | succ k6 => cases k6 with
                  | zero => omega
                  | succ k7 => cases k7 with
                    | zero => omega
                    | succ _ => rfl
    rw [hqr, hqs, hsp, hb]
    by_cases hsl : slAt v.val = true <;> by_cases hini : isInitAt v.val = true <;> simp [hsl, hini]

lemma mul_G_eq_Q_ps : ∀ n (hn : n < 400), (1 - X : PowerSeries ℚ) ^ 7 * G ⟨n, hn⟩ = Q_ps ⟨n, hn⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let v : Fin 400 := ⟨n, hn⟩
    have hunit : IsUnit (1 - (if slAt v.val then (X : PowerSeries ℚ) else 0)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      by_cases hsl : slAt v.val = true <;> simp [hsl]
    apply hunit.mul_left_cancel
    have h1 : (1 - (if slAt v.val then (X : PowerSeries ℚ) else 0)) * ((1 - X) ^ 7 * G v) =
        (1 - X) ^ 7 * ((1 - (if slAt v.val then X else 0)) * G v) := by ring
    rw [h1, G_eq v, mul_add, Finset.mul_sum, Q_ps_eq v]
    congr 1
    · by_cases hini : isInitAt v.val = true <;> simp [hini]
    · refine Finset.sum_congr rfl (fun u hu => ?_)
      have hult : u.val < n := ((cert_bwd v.isLt).2.1 u.val ((mem_predFinset_iff v u).mp hu)).1
      have hih := ih u.val hult u.isLt
      have hcomm : (1 - X : PowerSeries ℚ) ^ 7 * (X * G u) = X * ((1 - X) ^ 7 * G u) := by ring
      rw [hcomm, hih]

lemma coeff_target_poly (k : Nat) :
    PowerSeries.coeff k
      (64 + 281 * X - 1735 * X ^ 2 + 2546 * X ^ 3 - 335 * X ^ 4 - 1862 * X ^ 5 +
       787 * X ^ 6 + 767 * X ^ 7 - 426 * X ^ 8 - 148 * X ^ 9 + 93 * X ^ 10 : PowerSeries ℚ) =
      if k < 11 then (targetOff k : ℚ) - 204800 else 0 := by
  have hpoly :
      (64 + 281 * X - 1735 * X ^ 2 + 2546 * X ^ 3 - 335 * X ^ 4 - 1862 * X ^ 5 +
       787 * X ^ 6 + 767 * X ^ 7 - 426 * X ^ 8 - 148 * X ^ 9 + 93 * X ^ 10 : PowerSeries ℚ) =
      PowerSeries.C 64 + PowerSeries.C 281 * X - PowerSeries.C 1735 * X ^ 2 + PowerSeries.C 2546 * X ^ 3 -
      PowerSeries.C 335 * X ^ 4 - PowerSeries.C 1862 * X ^ 5 + PowerSeries.C 787 * X ^ 6 +
      PowerSeries.C 767 * X ^ 7 - PowerSeries.C 426 * X ^ 8 - PowerSeries.C 148 * X ^ 9 +
      PowerSeries.C 93 * X ^ 10 := by
    simp only [map_ofNat]
  rw [hpoly]
  simp only [map_sub, map_add, PowerSeries.coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow_nat]
  by_cases hk : k < 11
  · simp only [hk, ↓reduceIte]
    interval_cases k <;> simp [targetOff] <;> norm_num
  · simp only [hk, ↓reduceIte,
      show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega,
      show k ≠ 8 by omega, show k ≠ 9 by omega, show k ≠ 10 by omega]
    norm_num

theorem gf_identity :
    PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 7 =
      64 + 281 * X - 1735 * X ^ 2 + 2546 * X ^ 3 - 335 * X ^ 4 - 1862 * X ^ 5 +
      787 * X ^ 6 + 767 * X ^ 7 - 426 * X ^ 8 - 148 * X ^ 9 + 93 * X ^ 10 := by
  have hF : PowerSeries.mk (fun n => (a (n + 1) : ℚ)) = ∑ v : Fin 400, G v := by
    ext n
    rw [PowerSeries.coeff_mk, map_sum, a_succ_eq_sum_cnt, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp [G]
  rw [hF, Finset.sum_mul]
  have hsum : ∑ v : Fin 400, G v * (1 - X) ^ 7 = ∑ v : Fin 400, Q_ps v := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [mul_comm, mul_G_eq_Q_ps v.val v.isLt]
  rw [hsum]
  have hQ2 := (Bool.and_eq_true _ _).mp hQ
  ext k
  rw [map_sum, coeff_target_poly]
  have hsum_k : ∑ v : Fin 400, PowerSeries.coeff k (Q_ps v) =
      (∑ i ∈ Finset.Ico 0 400, (qRaw i k : ℚ)) - 204800 := by
    have h1 : ∀ v : Fin 400, PowerSeries.coeff k (Q_ps v) = (qRaw v.val k : ℚ) - 512 :=
      fun v => PowerSeries.coeff_mk k _
    have h2 : ∑ v : Fin 400, (qRaw v.val k : ℚ) = ∑ i ∈ Finset.Ico 0 400, (qRaw i k : ℚ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (qRaw i k : ℚ)) 400, Nat.Ico_zero_eq_range]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2]
    norm_num
  rw [hsum_k]
  by_cases hk : k < 11
  · simp only [hk, ↓reduceIte]
    have hnat := allRange_spec _ 5 0 11 hQ2.2 k (Nat.zero_le _) hk
    simp only [beq_iff_eq] at hnat
    rw [sumRange_eq_Ico (fun v => qRaw v k) 10 0 400 (by norm_num)] at hnat
    have hq : ∑ i ∈ Finset.Ico 0 400, (qRaw i k : ℚ) = (targetOff k : ℚ) := by
      exact_mod_cast hnat
    rw [hq]
  · simp only [hk, ↓reduceIte]
    have hqr : ∀ i ∈ Finset.Ico 0 400, (qRaw i k : ℚ) = 512 := by
      intro i _; unfold qRaw; simp [show ¬ (k < 11) by omega]
    rw [Finset.sum_congr rfl hqr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num

theorem recurrence_identity :
    ∀ n > 11, (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
      35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  intro n hn
  have hc := congrArg (PowerSeries.coeff (n - 1)) gf_identity
  rw [coeff_target_poly, if_neg (by omega)] at hc
  have hexp : (1 - X : PowerSeries ℚ) ^ 7 =
      1 - 7 * X + 21 * X ^ 2 - 35 * X ^ 3 + 35 * X ^ 4 - 21 * X ^ 5 + 7 * X ^ 6 - X ^ 7 := by ring
  rw [hexp] at hc
  let F : PowerSeries ℚ := PowerSeries.mk (fun k => (a (k + 1) : ℚ))
  have hmul : ∀ m (hm : m ≤ n - 1), PowerSeries.coeff (n - 1) (F * (X : PowerSeries ℚ) ^ m) = (a (n - m) : ℚ) := by
    intro m hm
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    simp only [hm, ↓reduceIte, F, PowerSeries.coeff_mk]
    congr 2; omega
  have hmul1 : PowerSeries.coeff (n - 1) (F * (X : PowerSeries ℚ)) = (a (n - 1) : ℚ) := by
    simpa [pow_one] using hmul 1 (by omega)
  have hF0 : PowerSeries.coeff (n - 1) F = (a n : ℚ) := by
    simp only [F, PowerSeries.coeff_mk]; congr 2; omega
  have hlhs : PowerSeries.coeff (n - 1)
      (F * (1 - 7 * X + 21 * X ^ 2 - 35 * X ^ 3 + 35 * X ^ 4 - 21 * X ^ 5 + 7 * X ^ 6 - X ^ 7)) =
      (a n : ℚ) - 7 * (a (n - 1) : ℚ) + 21 * (a (n - 2) : ℚ) - 35 * (a (n - 3) : ℚ) +
      35 * (a (n - 4) : ℚ) - 21 * (a (n - 5) : ℚ) + 7 * (a (n - 6) : ℚ) - (a (n - 7) : ℚ) := by
    have hring : F * (1 - 7 * X + 21 * X ^ 2 - 35 * X ^ 3 + 35 * X ^ 4 - 21 * X ^ 5 + 7 * X ^ 6 - X ^ 7) =
        F - (7 : ℚ) • (F * X) + (21 : ℚ) • (F * X ^ 2) - (35 : ℚ) • (F * X ^ 3) +
        (35 : ℚ) • (F * X ^ 4) - (21 : ℚ) • (F * X ^ 5) + (7 : ℚ) • (F * X ^ 6) - F * X ^ 7 := by
      simp only [Algebra.smul_def, map_ofNat]; ring
    rw [hring]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hF0, hmul1,
               hmul 2 (by omega), hmul 3 (by omega), hmul 4 (by omega),
               hmul 5 (by omega), hmul 6 (by omega), hmul 7 (by omega)]
  have hq : (a n : ℚ) = 7 * (a (n - 1) : ℚ) - 21 * (a (n - 2) : ℚ) + 35 * (a (n - 3) : ℚ) -
      35 * (a (n - 4) : ℚ) + 21 * (a (n - 5) : ℚ) - 7 * (a (n - 6) : ℚ) + (a (n - 7) : ℚ) := by
    linarith [hlhs.symm.trans hc]
  exact_mod_cast hq

end A223953Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a223953.main :=
  ⟨A223953Proof.gf_identity, A223953Proof.recurrence_identity⟩
