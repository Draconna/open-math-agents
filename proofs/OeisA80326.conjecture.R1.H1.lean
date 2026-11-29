import OMAReductions.R_OeisA80326_conjecture_R1

/-!
At index 1461 the denominator of the Möbius-weighted sum equals the
primorial. This certificate counts the prime factors by trial division
and evaluates the sum and product using exact rational arithmetic.
-/

open OeisA80326

private def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private theorem prime_of_mem_trial {p : ℕ} (hp : p ∈ trialPrimes) : p.Prime := by
  simp only [trialPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem mem_trial_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 38) :
    p ∈ trialPrimes := by
  have := hp.two_le
  interval_cases p <;> first | decide | norm_num at hp

private def factor (n : ℕ) : ℕ :=
  (trialPrimes.find? (fun p => n % p == 0)).getD n

private theorem factor_spec {n : ℕ} (hn : 1 < n) (hn' : n ≤ 1461) :
    (factor n).Prime ∧ factor n ∣ n := by
  unfold factor
  cases h : trialPrimes.find? (fun p => n % p == 0) with
  | some p =>
      have hmod : n % p = 0 := by simpa using List.find?_some h
      exact ⟨prime_of_mem_trial (List.mem_of_find?_eq_some h), Nat.dvd_of_mod_eq_zero hmod⟩
  | none =>
      simp only [Option.getD_none]
      refine ⟨?_, dvd_rfl⟩
      by_contra hp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hle : n.minFac ≤ 38 := by
        by_contra! hlarge
        have hpow := Nat.pow_le_pow_left (by omega : 39 ≤ n.minFac) 2
        norm_num at hpow
        omega
      have hm := mem_trial_of_prime (Nat.minFac_prime (by omega : n ≠ 1)) hle
      have miss := List.find?_eq_none.mp h _ hm
      simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at miss

private def factors (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | fuel + 1 => if n ≤ 1 then [] else factor n :: factors (n / factor n) fuel

private theorem factors_spec (fuel n : ℕ) (hn : 0 < n) (hbound : n ≤ 1461)
    (hpow : n ≤ 2 ^ fuel) :
    (factors n fuel).prod = n ∧ ∀ p ∈ factors n fuel, p.Prime := by
  induction fuel generalizing n with
  | zero =>
      norm_num at hpow
      have : n = 1 := by omega
      subst n
      simp [factors]
  | succ fuel ih =>
      by_cases h1 : n ≤ 1
      · have : n = 1 := by omega
        subst n
        simp [factors]
      · obtain ⟨hp, hd⟩ := factor_spec (by omega : 1 < n) hbound
        let q := n / factor n
        have hnq : factor n * q = n := Nat.mul_div_cancel' hd
        have qpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
        have qle : q ≤ 1461 := (Nat.div_le_self _ _).trans hbound
        have h2q := Nat.mul_le_mul_right q hp.two_le
        rw [hnq] at h2q
        rw [pow_succ] at hpow
        obtain ⟨prodq, primesq⟩ := ih q qpos qle (by omega)
        rw [factors, if_neg h1]
        constructor
        · rw [List.prod_cons]
          change factor n * (factors q fuel).prod = n
          rw [prodq, hnq]
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hmem
          · exact hp
          · exact primesq _ hmem

private def mobiusFast (n : ℕ) : ℤ :=
  let f := factors n 11
  if f.Nodup then (-1) ^ f.length else 0

private theorem mobiusFast_eq {n : ℕ} (hn : 0 < n) (hn' : n ≤ 1461) :
    mobiusFast n = ArithmeticFunction.moebius n := by
  obtain ⟨prod, primes⟩ := factors_spec 11 n hn hn' (by norm_num; omega)
  have perm := Nat.primeFactorsList_unique prod primes
  have du := perm.nodup_iff
  have ln := perm.length_eq
  simp only [mobiusFast, ArithmeticFunction.moebius, ArithmeticFunction.coe_mk,
    ArithmeticFunction.cardFactors_apply, Nat.squarefree_iff_nodup_primeFactorsList hn.ne', du, ln]

private def termFast (n : ℕ) : ℚ :=
  if mobiusFast n = 1 then n else if mobiusFast n = 0 then 1 else 1 / n

private theorem termFast_eq {n : ℕ} (hn : 0 < n) (hn' : n ≤ 1461) :
    termFast n = term n := by simp only [termFast, term, mobiusFast_eq hn hn']

private def stepPrimeProd (n : ℕ) : ℕ :=
  if 1 < n ∧ factor n = n then n else 1

private theorem stepPrimeProd_eq {n : ℕ} (hn' : n ≤ 1461) :
    stepPrimeProd n = if n.Prime then n else 1 := by
  have iffPrime : (1 < n ∧ factor n = n) ↔ n.Prime := by
    constructor
    · rintro ⟨h, hf⟩
      simpa only [hf] using (factor_spec h hn').1
    · intro hp
      obtain ⟨hp', hd⟩ := factor_spec hp.one_lt hn'
      exact ⟨hp.one_lt, (Nat.prime_dvd_prime_iff_eq hp' hp).mp hd⟩
  simp only [stepPrimeProd, iffPrime]

private def blockSum (start : ℕ) : ℕ → ℚ
  | 0 => 0
  | count + 1 => blockSum start count + termFast (start + count)

private def blockProd (start : ℕ) : ℕ → ℕ
  | 0 => 1
  | count + 1 => blockProd start count * stepPrimeProd (start + count)

private theorem blockSum_eq (start count : ℕ) (hs : 0 < start) (he : start + count ≤ 1462) :
    blockSum start count = ∑ i ∈ Finset.Ico start (start + count), term i := by
  induction count with
  | zero => simp [blockSum]
  | succ count ih =>
      rw [blockSum, Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih (by omega),
        termFast_eq (by omega) (by omega)]

private theorem blockProd_eq (start count : ℕ) (he : start + count ≤ 1462) :
    blockProd start count = ∏ i ∈ Finset.Ico start (start + count), if i.Prime then i else 1 := by
  induction count with
  | zero => simp [blockProd]
  | succ count ih =>
      rw [blockProd, Nat.add_succ, Finset.prod_Ico_succ_top (by omega), ih (by omega),
        stepPrimeProd_eq (by omega)]

private theorem sum_join {start count : ℕ} {earlier value : ℚ}
    (hl : 1 ≤ start) (hr : start + count ≤ 1462)
    (hp : (∑ i ∈ Finset.Ico 1 start, term i) = earlier)
    (hv : blockSum start count = value) :
    (∑ i ∈ Finset.Ico 1 (start + count), term i) = earlier + value := by
  rw [← Finset.sum_Ico_consecutive term hl (by omega : start ≤ start + count), hp,
    ← blockSum_eq start count hl hr, hv]

private theorem prod_join {start count earlier value : ℕ} (hr : start + count ≤ 1462)
    (hp : (∏ i ∈ Finset.Ico 0 start, if i.Prime then i else 1) = earlier)
    (hv : blockProd start count = value) :
    (∏ i ∈ Finset.Ico 0 (start + count), if i.Prime then i else 1) = earlier * value := by
  rw [← Finset.prod_Ico_consecutive _ (Nat.zero_le start) (by omega : start ≤ start + count), hp,
    ← blockProd_eq start count hr, hv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem exactSum :
    (∑ i ∈ Finset.Ico 1 1462, term i) = (2059114279834473190405049570952365143158501319602528208242358751808975763346457710639424106292717070147226523314648440033209890078007830180134184351797194651780228073343321127982819902249207630152119150018194133958246464870797302740143906168683914580127630550689066812114317627098463691324623212518598079881499728568976981099860943158317501125226499800701378095267411732936907860836648655382117130325378238892285568802764630919087821836338787490611678540844844831214909612628506871630952762079261470916179005494655742263618578464563627901408088968673202306775515867325890262448495082685302370754291854218449385258913153 : ℚ) / 6247052404820557308552043242111844057539526244534918999676976159853115165713984237894722456479000970184519257082813718940294817657719615199969722893021890108286581381110988804895805821995135811514873262152921548077788624296183730131498767951245405724956018580081815108850919230423125042343655997473983202832897259135663702678764926836751623744007534907931411266453947576686496806584355825352298645439630920392782942135343723222299889462344203134086197753099208421297865843903751456216317430549585428384668335217409358575621698706026446615929559357024456564300556834293949044406184247456171269290605703154698529410 := by
  have s1 : (∑ i ∈ Finset.Ico 1 1, term i) = 0 := by simp
  have s65 := sum_join (start := 1) (count := 64)
    (value := (10887226975976190366955279 : ℚ) / 16755483051343852997610) (by decide) (by decide) s1 (by decide +kernel)
  have s129 := sum_join (start := 65) (count := 64)
    (value := (304974669340777486132226696039360968 : ℚ) / 165997609364042043725578264478655) (by decide) (by decide) s65 (by decide +kernel)
  have s193 := sum_join (start := 129) (count := 64)
    (value := (73317487031143824911610110918158881321551 : ℚ) / 25751354029531002595006353221113256295) (by decide) (by decide) s129 (by decide +kernel)
  have s257 := sum_join (start := 193) (count := 64)
    (value := (2705029311266245441109322691903786140302 : ℚ) / 555210320272369359221108636419453185) (by decide) (by decide) s193 (by decide +kernel)
  have s321 := sum_join (start := 257) (count := 64)
    (value := (12421647888695954370415721275781925203376409313 : ℚ) / 2364643746069440355061356053610385114072830) (by decide) (by decide) s257 (by decide +kernel)
  have s385 := sum_join (start := 321) (count := 64)
    (value := (9041959131762112268967446015209480287409 : ℚ) / 1363784919084837380117928511631674690) (by decide) (by decide) s321 (by decide +kernel)
  have s449 := sum_join (start := 385) (count := 64)
    (value := (15640270551536562853785187624048419235225622487 : ℚ) / 1990095573161872710596986565677069678177534) (by decide) (by decide) s385 (by decide +kernel)
  have s513 := sum_join (start := 449) (count := 64)
    (value := (379544509612282019557582178824392423013739872487 : ℚ) / 37522789967930568035302612785337827842541930) (by decide) (by decide) s449 (by decide +kernel)
  have s577 := sum_join (start := 513) (count := 64)
    (value := (14448390520942823298834958893794541484 : ℚ) / 1154299030548548866564820375866035) (by decide) (by decide) s513 (by decide +kernel)
  have s641 := sum_join (start := 577) (count := 64)
    (value := (1310537217708006648579947416019323172333070483406143724 : ℚ) / 134289613703431993537268186486595025257443062003395) (by decide) (by decide) s577 (by decide +kernel)
  have s705 := sum_join (start := 641) (count := 64)
    (value := (530386654828409872993310700785109480900081131904122449 : ℚ) / 40902698885270980465581322462280276242129597218518) (by decide) (by decide) s641 (by decide +kernel)
  have s769 := sum_join (start := 705) (count := 64)
    (value := (593914538603449486902836362664144961846990761419 : ℚ) / 40268055721100923878699665410620572253929910) (by decide) (by decide) s705 (by decide +kernel)
  have s833 := sum_join (start := 769) (count := 64)
    (value := (194816553427346019978740052447108632430430388585081474 : ℚ) / 12208825860806525819457991946275659294455553329865) (by decide) (by decide) s769 (by decide +kernel)
  have s897 := sum_join (start := 833) (count := 64)
    (value := (1077122640272677974772635906648521109179801925 : ℚ) / 65406936748258471058701124987355572140694) (by decide) (by decide) s833 (by decide +kernel)
  have s961 := sum_join (start := 897) (count := 64)
    (value := (3101668472121097486696278622914452529825432203 : ℚ) / 151863764292009768368508728556272031599874) (by decide) (by decide) s897 (by decide +kernel)
  have s1025 := sum_join (start := 961) (count := 64)
    (value := (2111330939271018781532373103154912713079228357089569050665295 : ℚ) / 133055692439120952001978270971192514398239012641195097871) (by decide) (by decide) s961 (by decide +kernel)
  have s1089 := sum_join (start := 1025) (count := 64)
    (value := (34417275769549302068182741162132938187622114684371501088 : ℚ) / 2031594197447433196691323101098527835510972170329135) (by decide) (by decide) s1025 (by decide +kernel)
  have s1153 := sum_join (start := 1089) (count := 64)
    (value := (24399353204222024744240602332435824649661083428452544 : ℚ) / 1031161169748682593085554219883665717489162770565) (by decide) (by decide) s1089 (by decide +kernel)
  have s1217 := sum_join (start := 1153) (count := 64)
    (value := (302532609937272750612544018157264122845456541155111 : ℚ) / 11594835310940681778137494217602229171073747335) (by decide) (by decide) s1153 (by decide +kernel)
  have s1281 := sum_join (start := 1217) (count := 64)
    (value := (809193302803069922359656289383397139174312229493875307 : ℚ) / 32414389051416535236201443036933711402593465344570) (by decide) (by decide) s1217 (by decide +kernel)
  have s1345 := sum_join (start := 1281) (count := 64)
    (value := (195415316215390231355700681122829651547938491654164081 : ℚ) / 7084881734156394694880343587624897906276885867146) (by decide) (by decide) s1281 (by decide +kernel)
  have s1409 := sum_join (start := 1345) (count := 64)
    (value := (66134104737595565574066424843487470628256873787 : ℚ) / 1923117346479967763891203012112922607233010) (by decide) (by decide) s1345 (by decide +kernel)
  have s1462 := sum_join (start := 1409) (count := 53)
    (value := (52430807009286905908822761700793758293821607854834172446039 : ℚ) / 3046352140994323219916797955905585698908701541885469330) (by decide) (by decide) s1409 (by decide +kernel)
  rw [show (1409 : ℕ) + 53 = 1462 by decide] at s1462
  exact s1462.trans (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem exactProd :
    (∏ i ∈ Finset.Ico 0 1462, if i.Prime then i else 1) = 6247052404820557308552043242111844057539526244534918999676976159853115165713984237894722456479000970184519257082813718940294817657719615199969722893021890108286581381110988804895805821995135811514873262152921548077788624296183730131498767951245405724956018580081815108850919230423125042343655997473983202832897259135663702678764926836751623744007534907931411266453947576686496806584355825352298645439630920392782942135343723222299889462344203134086197753099208421297865843903751456216317430549585428384668335217409358575621698706026446615929559357024456564300556834293949044406184247456171269290605703154698529410 := by
  have p0 : (∏ i ∈ Finset.Ico 0 0, if i.Prime then i else 1) = 1 := by simp
  have p64 := prod_join (start := 0) (count := 64)
    (value := 117288381359406970983270) (by decide) p0 (by decide +kernel)
  have p128 := prod_join (start := 64) (count := 64)
    (value := 34227405074603836560875299) (by decide) p64 (by decide +kernel)
  have p192 := prod_join (start := 128) (count := 64)
    (value := 256793888096697409033264943) (by decide) p128 (by decide +kernel)
  have p256 := prod_join (start := 192) (count := 64)
    (value := 62340438891512738845905557) (by decide) p192 (by decide +kernel)
  have p320 := prod_join (start := 256) (count := 64)
    (value := 301267963553611276612954292159) (by decide) p256 (by decide +kernel)
  have p384 := prod_join (start := 320) (count := 64)
    (value := 34016907601341606554861509) (by decide) p320 (by decide +kernel)
  have p448 := prod_join (start := 384) (count := 64)
    (value := 162157604668856339267685413) (by decide) p384 (by decide +kernel)
  have p512 := prod_join (start := 448) (count := 64)
    (value := 299290972763320133394249691187) (by decide) p448 (by decide +kernel)
  have p576 := prod_join (start := 512) (count := 64)
    (value := 8215537233973873594969) (by decide) p512 (by decide +kernel)
  have p640 := prod_join (start := 576) (count := 64)
    (value := 6483719828515194507368228419) (by decide) p576 (by decide +kernel)
  have p704 := prod_join (start := 640) (count := 64)
    (value := 11433885541164398888777290630271) (by decide) p640 (by decide +kernel)
  have p768 := prod_join (start := 704) (count := 64)
    (value := 64530827834721520501382519) (by decide) p704 (by decide +kernel)
  have p832 := prod_join (start := 768) (count := 64)
    (value := 113321234170480523785229005973) (by decide) p768 (by decide +kernel)
  have p896 := prod_join (start := 832) (count := 64)
    (value := 275141181991956514984411271) (by decide) p832 (by decide +kernel)
  have p960 := prod_join (start := 896) (count := 64)
    (value := 561343868648228916045269) (by decide) p896 (by decide +kernel)
  have p1024 := prod_join (start := 960) (count := 64)
    (value := 947464913227862193512902224467) (by decide) p960 (by decide +kernel)
  have p1088 := prod_join (start := 1024) (count := 64)
    (value := 1598853368702008111243172987) (by decide) p1024 (by decide +kernel)
  have p1152 := prod_join (start := 1088) (count := 64)
    (value := 2608319532601379553722288333) (by decide) p1088 (by decide +kernel)
  have p1216 := prod_join (start := 1152) (count := 64)
    (value := 3825698895851610840615187) (by decide) p1152 (by decide +kernel)
  have p1280 := prod_join (start := 1216) (count := 64)
    (value := 7153956267180263163725756249) (by decide) p1216 (by decide +kernel)
  have p1344 := prod_join (start := 1280) (count := 64)
    (value := 14186054629682802102290494741817) (by decide) p1280 (by decide +kernel)
  have p1408 := prod_join (start := 1344) (count := 64)
    (value := 4935243328256369) (by decide) p1344 (by decide +kernel)
  have p1462 := prod_join (start := 1408) (count := 54)
    (value := 37526315813876684750365077621293) (by decide) p1408 (by decide +kernel)
  exact p1462

set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_OeisA80326_conjecture_R1.H1 := by
  intro M hM
  refine ⟨1461, by omega, by decide, ?_⟩
  unfold a primorial
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_filter, ← Nat.Ico_zero_eq_range]
  simp only [show (1461 : ℕ) + 1 = 1462 by decide]
  rw [exactSum, exactProd]
  decide +kernel
