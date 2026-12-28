"""Select or checkpoint new editorial work. The ledger lives in Git."""
import argparse
import json
from pipeline import LEDGER, queue
from registry import STATES, catalogue


def checkpoint(reg, code, state, instruction, path=LEDGER):
    ledger = json.loads(path.read_text(encoding="utf-8"))
    jobs = queue(reg,ledger)
    if code not in jobs or state not in STATES[1:4] or not instruction.strip():
        raise ValueError("Choose a known job, active stage and nonempty next step")
    old = jobs[code]["state"]
    if STATES.index(state) > STATES.index(old)+1:
        raise ValueError("Complete the intervening editorial stage first")
    ledger[code] = {**ledger.get(code,{}),"state":state,"next":instruction.strip()}
    queue(reg,ledger)
    tmp = path.with_suffix(".json.tmp")
    with tmp.open("x", encoding="utf-8") as f:
        json.dump(ledger, f, ensure_ascii=False, indent=2)
        f.write("\n")
    tmp.replace(path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("code", nargs="?", help="Show one task or update a checkpoint")
    cli.add_argument("--state", choices=STATES[1:4])
    cli.add_argument("--next", help="Specific action to resume after interruption")
    cli.add_argument("--pending",action="store_true",help="Select first pending task in catalogue order")
    args = cli.parse_args()
    reg = catalogue()
    if args.state or args.next:
        if not (args.code and args.state and args.next):
            cli.error("Supply a code, --state and --next together")
        checkpoint(reg,args.code,args.state,args.next)
    jobs = queue(reg,json.loads(LEDGER.read_text(encoding="utf-8")))
    if args.code and args.code not in jobs:
        cli.error("Unknown edition code")
    for key, job in jobs.items():
        if args.code and args.code != key:
            continue
        if not args.code and args.pending != (job["state"]=="Pending"):
            continue
        print(key,reg.items[key]["text"],job["state"],job.get("next",""),sep=" · ")
        if args.pending:
            break


if __name__ == "__main__":
    main()
