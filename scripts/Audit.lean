module

import Solution
import all ChessPerfectPlay.Chess5154.Adaptive
import all ChessPerfectPlay.Chess5154.Arena
import all ChessPerfectPlay.Chess5154.Attrition
import all ChessPerfectPlay.Chess5154.Battery
import all ChessPerfectPlay.Chess5154.BitCheck
import all ChessPerfectPlay.Chess5154.BitLines
import all ChessPerfectPlay.Chess5154.BitMove
import all ChessPerfectPlay.Chess5154.BitPatterns
import all ChessPerfectPlay.Chess5154.BitState
import all ChessPerfectPlay.Chess5154.Bits
import all ChessPerfectPlay.Chess5154.Census
import all ChessPerfectPlay.Chess5154.CheckPatrol
import all ChessPerfectPlay.Chess5154.Checkpoint
import all ChessPerfectPlay.Chess5154.Choice
import all ChessPerfectPlay.Chess5154.Collision
import all ChessPerfectPlay.Chess5154.Contact
import all ChessPerfectPlay.Chess5154.Continuation
import all ChessPerfectPlay.Chess5154.Crosstable
import all ChessPerfectPlay.Chess5154.CutPlan
import all ChessPerfectPlay.Chess5154.Deadline
import all ChessPerfectPlay.Chess5154.Delay
import all ChessPerfectPlay.Chess5154.DelayBlack
import all ChessPerfectPlay.Chess5154.DelayBoth
import all ChessPerfectPlay.Chess5154.DelayBox
import all ChessPerfectPlay.Chess5154.DelayCheck
import all ChessPerfectPlay.Chess5154.DelayConflict
import all ChessPerfectPlay.Chess5154.DelayCover
import all ChessPerfectPlay.Chess5154.DelayFixedA2A3
import all ChessPerfectPlay.Chess5154.DelayFixedA2A4
import all ChessPerfectPlay.Chess5154.DelayFixedB1A3
import all ChessPerfectPlay.Chess5154.DelayFixedB1C3
import all ChessPerfectPlay.Chess5154.DelayFixedB2B3
import all ChessPerfectPlay.Chess5154.DelayFixedB2B4
import all ChessPerfectPlay.Chess5154.DelayFixedC2C3
import all ChessPerfectPlay.Chess5154.DelayFixedC2C4
import all ChessPerfectPlay.Chess5154.DelayFixedD2D3
import all ChessPerfectPlay.Chess5154.DelayFixedD2D4
import all ChessPerfectPlay.Chess5154.DelayFixedE2E3
import all ChessPerfectPlay.Chess5154.DelayFixedE2E4
import all ChessPerfectPlay.Chess5154.DelayFixedF2F3
import all ChessPerfectPlay.Chess5154.DelayFixedF2F4
import all ChessPerfectPlay.Chess5154.DelayFixedG1F3
import all ChessPerfectPlay.Chess5154.DelayFixedG1H3
import all ChessPerfectPlay.Chess5154.DelayFixedG2G3
import all ChessPerfectPlay.Chess5154.DelayFixedG2G4
import all ChessPerfectPlay.Chess5154.DelayFixedH2H3
import all ChessPerfectPlay.Chess5154.DelayFixedH2H4
import all ChessPerfectPlay.Chess5154.DelayFixedRoot
import all ChessPerfectPlay.Chess5154.DelayFork
import all ChessPerfectPlay.Chess5154.DelayJoin
import all ChessPerfectPlay.Chess5154.DelayKnownE2E3
import all ChessPerfectPlay.Chess5154.DelayKnownE2E4
import all ChessPerfectPlay.Chess5154.DelayLight
import all ChessPerfectPlay.Chess5154.DelayList
import all ChessPerfectPlay.Chess5154.DelayLists
import all ChessPerfectPlay.Chess5154.DelayMenu
import all ChessPerfectPlay.Chess5154.DelayPlan
import all ChessPerfectPlay.Chess5154.DelayPublication
import all ChessPerfectPlay.Chess5154.DelayQueen
import all ChessPerfectPlay.Chess5154.DelayRay
import all ChessPerfectPlay.Chess5154.DelayRefute
import all ChessPerfectPlay.Chess5154.DelaySacrifice
import all ChessPerfectPlay.Chess5154.DelaySeat
import all ChessPerfectPlay.Chess5154.DelaySix
import all ChessPerfectPlay.Chess5154.DelayStatements
import all ChessPerfectPlay.Chess5154.DelayTempo
import all ChessPerfectPlay.Chess5154.DelayTestA2A3
import all ChessPerfectPlay.Chess5154.DelayTestA2A4
import all ChessPerfectPlay.Chess5154.DelayTestB1A3
import all ChessPerfectPlay.Chess5154.DelayTestB1C3
import all ChessPerfectPlay.Chess5154.DelayTestB2B3
import all ChessPerfectPlay.Chess5154.DelayTestB2B4
import all ChessPerfectPlay.Chess5154.DelayTestC2C3
import all ChessPerfectPlay.Chess5154.DelayTestC2C4
import all ChessPerfectPlay.Chess5154.DelayTestD2D3
import all ChessPerfectPlay.Chess5154.DelayTestD2D4
import all ChessPerfectPlay.Chess5154.DelayTestE2E3
import all ChessPerfectPlay.Chess5154.DelayTestE2E4
import all ChessPerfectPlay.Chess5154.DelayTestF2F3
import all ChessPerfectPlay.Chess5154.DelayTestF2F4
import all ChessPerfectPlay.Chess5154.DelayTestG1F3
import all ChessPerfectPlay.Chess5154.DelayTestG1H3
import all ChessPerfectPlay.Chess5154.DelayTestG2G3
import all ChessPerfectPlay.Chess5154.DelayTestG2G4
import all ChessPerfectPlay.Chess5154.DelayTestH2H3
import all ChessPerfectPlay.Chess5154.DelayTestH2H4
import all ChessPerfectPlay.Chess5154.DelayTestRoot
import all ChessPerfectPlay.Chess5154.DelayTrio
import all ChessPerfectPlay.Chess5154.DelayTwo
import all ChessPerfectPlay.Chess5154.DelayUniform
import all ChessPerfectPlay.Chess5154.DelayUnique
import all ChessPerfectPlay.Chess5154.DelayVision
import all ChessPerfectPlay.Chess5154.DelayWhite
import all ChessPerfectPlay.Chess5154.Deployment
import all ChessPerfectPlay.Chess5154.Duel
import all ChessPerfectPlay.Chess5154.DuelEnd
import all ChessPerfectPlay.Chess5154.DuelPath
import all ChessPerfectPlay.Chess5154.DuelStart
import all ChessPerfectPlay.Chess5154.EarlyFrame
import all ChessPerfectPlay.Chess5154.Entitlement
import all ChessPerfectPlay.Chess5154.Exchange
import all ChessPerfectPlay.Chess5154.ExchangePlan
import all ChessPerfectPlay.Chess5154.ExtraOption
import all ChessPerfectPlay.Chess5154.FinalClock
import all ChessPerfectPlay.Chess5154.FirstContact
import all ChessPerfectPlay.Chess5154.FirstLoss
import all ChessPerfectPlay.Chess5154.Formation
import all ChessPerfectPlay.Chess5154.Frozen
import all ChessPerfectPlay.Chess5154.GuardMove
import all ChessPerfectPlay.Chess5154.HalfMove
import all ChessPerfectPlay.Chess5154.Inaccessible
import all ChessPerfectPlay.Chess5154.InitiativeTree
import all ChessPerfectPlay.Chess5154.JoinBoard
import all ChessPerfectPlay.Chess5154.JoinPawn
import all ChessPerfectPlay.Chess5154.JoinSource
import all ChessPerfectPlay.Chess5154.JoinTarget
import all ChessPerfectPlay.Chess5154.Key
import all ChessPerfectPlay.Chess5154.KnightTempo
import all ChessPerfectPlay.Chess5154.LiftMove
import all ChessPerfectPlay.Chess5154.Line
import all ChessPerfectPlay.Chess5154.Marker
import all ChessPerfectPlay.Chess5154.Mask
import all ChessPerfectPlay.Chess5154.Median
import all ChessPerfectPlay.Chess5154.Mirror
import all ChessPerfectPlay.Chess5154.MirrorMoves
import all ChessPerfectPlay.Chess5154.MirrorPlay
import all ChessPerfectPlay.Chess5154.MissingKey
import all ChessPerfectPlay.Chess5154.Moves
import all ChessPerfectPlay.Chess5154.MutualLoss
import all ChessPerfectPlay.Chess5154.Opening
import all ChessPerfectPlay.Chess5154.OpeningCycle
import all ChessPerfectPlay.Chess5154.Optimal
import all ChessPerfectPlay.Chess5154.Orbit
import all ChessPerfectPlay.Chess5154.Pack
import all ChessPerfectPlay.Chess5154.Packing
import all ChessPerfectPlay.Chess5154.Pass
import all ChessPerfectPlay.Chess5154.Patrol
import all ChessPerfectPlay.Chess5154.Play
import all ChessPerfectPlay.Chess5154.Policy
import all ChessPerfectPlay.Chess5154.Prefix
import all ChessPerfectPlay.Chess5154.Progress
import all ChessPerfectPlay.Chess5154.Race
import all ChessPerfectPlay.Chess5154.Raid
import all ChessPerfectPlay.Chess5154.RaidCheck
import all ChessPerfectPlay.Chess5154.ReadMove
import all ChessPerfectPlay.Chess5154.Recall
import all ChessPerfectPlay.Chess5154.Recapture
import all ChessPerfectPlay.Chess5154.Recovery
import all ChessPerfectPlay.Chess5154.Reduction
import all ChessPerfectPlay.Chess5154.Reflect
import all ChessPerfectPlay.Chess5154.Rejoin
import all ChessPerfectPlay.Chess5154.Relay
import all ChessPerfectPlay.Chess5154.RelayLine
import all ChessPerfectPlay.Chess5154.RelayOpening
import all ChessPerfectPlay.Chess5154.Replies
import all ChessPerfectPlay.Chess5154.ReplyPair
import all ChessPerfectPlay.Chess5154.Reset
import all ChessPerfectPlay.Chess5154.ReturnCheck
import all ChessPerfectPlay.Chess5154.Returns
import all ChessPerfectPlay.Chess5154.Roster
import all ChessPerfectPlay.Chess5154.SameHalf
import all ChessPerfectPlay.Chess5154.Sanctuary
import all ChessPerfectPlay.Chess5154.Score
import all ChessPerfectPlay.Chess5154.Search
import all ChessPerfectPlay.Chess5154.Shadow
import all ChessPerfectPlay.Chess5154.Shelter
import all ChessPerfectPlay.Chess5154.Shortest
import all ChessPerfectPlay.Chess5154.Sidestep
import all ChessPerfectPlay.Chess5154.SixBoard
import all ChessPerfectPlay.Chess5154.SixCore
import all ChessPerfectPlay.Chess5154.SixExit
import all ChessPerfectPlay.Chess5154.SixGuard
import all ChessPerfectPlay.Chess5154.SixMove
import all ChessPerfectPlay.Chess5154.SixResponse
import all ChessPerfectPlay.Chess5154.SixStay
import all ChessPerfectPlay.Chess5154.SmallBoard
import all ChessPerfectPlay.Chess5154.SmallMate
import all ChessPerfectPlay.Chess5154.SmallMoves
import all ChessPerfectPlay.Chess5154.SmallSafety
import all ChessPerfectPlay.Chess5154.SmallScript
import all ChessPerfectPlay.Chess5154.Spacing
import all ChessPerfectPlay.Chess5154.Stamp
import all ChessPerfectPlay.Chess5154.Stencil
import all ChessPerfectPlay.Chess5154.StencilHost
import all ChessPerfectPlay.Chess5154.StencilStep
import all ChessPerfectPlay.Chess5154.Sustain
import all ChessPerfectPlay.Chess5154.Switches
import all ChessPerfectPlay.Chess5154.Synchronize
import all ChessPerfectPlay.Chess5154.Table
import all ChessPerfectPlay.Chess5154.Tandem
import all ChessPerfectPlay.Chess5154.Tempo
import all ChessPerfectPlay.Chess5154.Threat
import all ChessPerfectPlay.Chess5154.Timing
import all ChessPerfectPlay.Chess5154.Uniform
import all ChessPerfectPlay.Chess5154.Universal
import all ChessPerfectPlay.Chess5154.Vacated
import all ChessPerfectPlay.Chess5154.WaitingSide
import all ChessPerfectPlay.Chess5154.Watch
import all ChessPerfectPlay.Chess5154.Window
import all ChessPerfectPlay.Chess5154.WinningMove
import all ChessPerfectPlay.Chess5154.WinningPolicy
import all ChessPerfectPlay.Chess5154.Zone
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut mods := 0
  let mut count := 0
  let mut proofs := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`ChessPerfectPlay.Chess5154).isPrefixOf mod then continue
    mods := mods + 1
    for entry in data.constants do
      let some decl := env.find? entry.name | throwError "Missing declaration {entry.name}"
      count := count + 1
      if let .axiomInfo _ := decl then throwError "New axiom {decl.name}"
      let deps ← collectAxioms decl.name
      for ax in deps do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "Unexpected axiom {ax} for {decl.name}"
        unless used.contains ax do used := used.push ax
      if let .thmInfo _ := decl then proofs := proofs + 1
  unless mods == 202 && proofs > 0 do throwError "Audit scope failure"
  IO.println s!"PASS {mods} modules, {count} constants including {proofs} theorem constants, dependencies {used}"

#print axioms Chess.DelayedInformation.fixed_limits

#print axioms Chess.DelayedInformation.lag_limits

#print axioms Chess.DelayedInformation.one_bit_plans

#print axioms Chess.DelayedInformation.unique_after_e_pawn

#print axioms Chess.DelayedInformation.delayed_nonloss
