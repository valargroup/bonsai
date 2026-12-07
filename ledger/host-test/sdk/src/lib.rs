//! Host stand-ins for the parts of `ledger_device_sdk` 1.42.2 that the app's source in
//! `ledger/src` names. They keep the SDK's signatures and the behaviour the app relies on: a
//! command's header and data, a response buffer that holds at most 271 bytes before the status
//! word, and a random source. They draw nothing, talk to no transport and never run
//! `sample_main`.

pub mod io {
    use std::marker::PhantomData;

    /// The SDK's default buffer: one short APDU and its status word.
    pub const DEFAULT_BUF_SIZE: usize = 273;

    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct ApduHeader {
        pub cla: u8,
        pub ins: u8,
        pub p1: u8,
        pub p2: u8,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Reply(pub u16);

    /// The status words that the SDK defines and the app names.
    #[repr(u16)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum StatusWords {
        Ok = 0x9000,
        BadCla = 0x6e00,
        BadLen = 0x6e03,
    }

    impl From<StatusWords> for Reply {
        fn from(sw: StatusWords) -> Reply {
            Reply(sw as u16)
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum CommError {
        Overflow,
        IoError,
    }

    /// The app's transport. Only `sample_main` and the bench's `serve` use it, and no test
    /// calls either.
    pub struct Comm {
        _private: (),
    }

    impl Comm {
        pub fn set_expected_cla(&mut self, _cla: u8) {}

        pub fn next_command(&mut self) -> Command<'_> {
            unimplemented!("the host build never runs the app's command loop")
        }

        pub fn send<T: Into<Reply>>(&mut self, _data: &[u8], _reply: T) -> Result<(), CommError> {
            unimplemented!("the host build never runs the app's command loop")
        }
    }

    pub struct CommStorage {
        _private: (),
    }

    impl CommStorage {
        #[allow(clippy::new_without_default)]
        pub const fn new() -> Self {
            CommStorage { _private: () }
        }
    }

    pub fn init_comm(_storage: &'static CommStorage) -> &'static mut Comm {
        unimplemented!("the host build never runs the app's command loop")
    }

    /// One command: its header and its data.
    pub struct Command<'a> {
        header: ApduHeader,
        data: &'a [u8],
    }

    impl<'a> Command<'a> {
        /// A command as the SDK hands it to the app, after the SDK's own checks of the class
        /// byte and the length.
        pub fn new(header: ApduHeader, data: &'a [u8]) -> Self {
            Command { header, data }
        }

        pub fn decode<T>(&self) -> Result<T, Reply>
        where
            T: TryFrom<ApduHeader>,
            Reply: From<<T as TryFrom<ApduHeader>>::Error>,
        {
            T::try_from(self.header).map_err(Reply::from)
        }

        pub fn get_data(&self) -> &[u8] {
            self.data
        }

        pub fn into_response(self) -> CommandResponse<'a> {
            CommandResponse {
                staged: Vec::new(),
                _command: PhantomData,
            }
        }
    }

    /// The reply the app stages for one command.
    pub struct CommandResponse<'a> {
        staged: Vec<u8>,
        _command: PhantomData<&'a ()>,
    }

    impl CommandResponse<'_> {
        /// Appends `src`, keeping two bytes of the buffer for the status word as the SDK does.
        pub fn append(&mut self, src: &[u8]) -> Result<&mut Self, CommError> {
            if self.staged.len() + src.len() > DEFAULT_BUF_SIZE - 2 {
                return Err(CommError::Overflow);
            }
            self.staged.extend_from_slice(src);
            Ok(self)
        }

        pub fn send<T: Into<Reply>>(self, _reply: T) -> Result<(), CommError> {
            Ok(())
        }

        /// The bytes staged so far. Not in the SDK: the host tests read the reply here.
        pub fn staged(&self) -> &[u8] {
            &self.staged
        }
    }
}

pub mod nbgl {
    pub struct NbglGlyph {
        _private: (),
    }

    impl NbglGlyph {
        pub const fn from_include(_image: ()) -> Self {
            NbglGlyph { _private: () }
        }
    }

    pub struct NbglHomeAndSettings {
        _private: (),
    }

    impl NbglHomeAndSettings {
        #[allow(clippy::new_without_default)]
        pub fn new() -> Self {
            NbglHomeAndSettings { _private: () }
        }

        pub fn glyph(self, _glyph: &NbglGlyph) -> Self {
            self
        }

        pub fn infos(self, _name: &str, _version: &str, _author: &str) -> Self {
            self
        }

        pub fn tagline(self, _tagline: &str) -> Self {
            self
        }

        pub fn show_and_return(&mut self) {}
    }
}

pub mod random {
    use std::cell::Cell;

    thread_local! {
        static NEXT: Cell<u8> = const { Cell::new(1) };
    }

    /// The device's random source, replaced by a per-thread counter so that tests repeat. Each
    /// call starts one higher than the last, so successive calls give different bytes, and no
    /// byte is zero.
    pub fn rand_bytes(out: &mut [u8]) {
        let start = NEXT.with(|next| {
            let start = next.get();
            next.set(start.wrapping_add(1).max(1));
            start
        });
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = start.wrapping_add(i as u8).max(1);
        }
    }
}

pub fn exiting_panic(_info: &core::panic::PanicInfo) -> ! {
    unreachable!("the host build keeps the standard panic handler")
}

#[macro_export]
macro_rules! include_gif {
    ($($image:tt)*) => {
        ()
    };
}

#[macro_export]
macro_rules! set_panic {
    ($handler:expr) => {};
}

#[macro_export]
macro_rules! define_comm {
    ($name:ident) => {
        static $name: $crate::io::CommStorage = $crate::io::CommStorage::new();
    };
}
