"""Fetch one exact upstream stylesheet. Preserve any different local file."""
import hashlib
from pathlib import Path
from urllib.request import urlopen
from build import STYLE_SHA, STYLE_URL, verify_style


def main():
    folder = Path(__file__).resolve().parent
    dest = folder / "jmlr2e.sty"
    if not dest.exists():
        with urlopen(STYLE_URL, timeout=45) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Unexpected stylesheet. No file written.")
        with dest.open("xb") as out:
            out.write(data)
    verify_style(folder)
    print("Verified jmlr2e.sty", STYLE_SHA)


if __name__ == "__main__":
    main()
